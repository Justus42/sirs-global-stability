"""Computer-assisted proof (Newton-Kantorovich in l^1 of Fourier coefficients) for the limit equations of the pair ring:
  a' = L m a (S(P a) - a),   v' = L m (1 - S(P a) v),   P' = L c P (v - P),   (S f)(t) = f(t + 1/n),  period 1, unknown a, v, P, L.
The residual is computed with exact integer arithmetic, matrix products with an a priori rounding bound (SATZ.md, section 4).
usage: limit_proof.py start.npz n m0 c0 K [shift of L, control only]"""
import numpy as np, sys, time, json
from fractions import Fraction as Fr
from mpmath import mp, mpf, cos, sin, pi
n,m0,c0=int(sys.argv[2]),Fr(sys.argv[3]),Fr(sys.argv[4]); K=int(sys.argv[5]); d=np.load(sys.argv[1]); T0=time.time()
S=140; ONE=1<<S; mp.prec=S+40; u=2.0**-53
def fx(x): return int(mp.nint(mpf(x)*ONE))
TWOPI=fx(2*pi)
# --- exact fixed-point polynomial arithmetic (complex lists of ints scaled by 2^S) ---
def kron(a,b):                       # exact product of two integer coefficient lists, by one big multiplication
    B=2*S+60; nb=(B+7)//8; B=8*nb
    def pack(c): 
        pos=b''.join((x if x>0 else 0).to_bytes(nb,'little') for x in c); neg=b''.join((-x if x<0 else 0).to_bytes(nb,'little') for x in c)
        return int.from_bytes(pos,'little')-int.from_bytes(neg,'little')
    L=len(a)+len(b)-1; p=pack(a)*pack(b); off=1<<(B-1); p+=sum_off(L,B,off); by=p.to_bytes(nb*(L+1),'little')
    return [int.from_bytes(by[nb*i:nb*(i+1)],'little')-off for i in range(L)]
_so={}
def sum_off(L,B,off):
    if (L,B) not in _so: _so[(L,B)]=int.from_bytes(off.to_bytes(B//8,'little')*L,'little')
    return _so[(L,B)]
def mul(x,y):                        # product of trigonometric polynomials, coefficients rounded to 2^-S
    (a,b),(c,e)=x,y; ac=kron(a,c); be=kron(b,e); s=kron([p+q for p,q in zip(a,b)],[p+q for p,q in zip(c,e)])
    h=ONE>>1; return [(p-q+h)>>S for p,q in zip(ac,be)],[(r-p-q+h)>>S for p,q,r in zip(ac,be,s)]
def pad(x,D): 
    e=D-(len(x[0])-1)//2; z=[0]*e; return z+x[0]+z,z+x[1]+z
def add(x,y,s=1):
    D=max(len(x[0]),len(y[0]))//2; x,y=pad(x,D),pad(y,D); return [p+s*q for p,q in zip(x[0],y[0])],[p+s*q for p,q in zip(x[1],y[1])]
def scal(x,f): q=f.denominator; return [(p*f.numerator)//q for p in x[0]],[(p*f.numerator)//q for p in x[1]]
def scI(x,l): return [(p*l)>>S for p in x[0]],[(p*l)>>S for p in x[1]]
sig=[(fx(cos(2*pi*k/n)),fx(sin(2*pi*k/n))) for k in range(n)]
def shift(x):
    D=len(x[0])//2; re=[];im=[]
    for i,(p,q) in enumerate(zip(*x)): c,s=sig[(i-D)%n]; re.append((p*c-q*s)>>S); im.append((p*s+q*c)>>S)
    return re,im
def ddt(x): D=len(x[0])//2; return [(-(i-D)*TWOPI*q)>>S for i,q in enumerate(x[1])],[((i-D)*TWOPI*p)>>S for i,p in enumerate(x[0])]
def fl(x): return np.array([p/ONE for p in x[0]])+1j*np.array([p/ONE for p in x[1]])   # int/int is correctly rounded in Python
def fromfl(z): z=np.asarray(z); return [int(round(Fr(float(t))*ONE)) for t in z.real],[int(round(Fr(float(t))*ONE)) for t in z.imag]
def sym(z): return (z+np.conj(z[::-1]))/2
def F(lam,a,v,P):
    Q=shift(mul(P,a)); N1=mul(a,add(Q,a,-1)); N2=scal(mul(Q,v),Fr(-1)); N2[0][len(N2[0])//2]+=ONE; N3=mul(P,add(v,P,-1))
    f1=add(ddt(a),scI(scal(N1,m0),lam),-1); f2=add(ddt(v),scI(scal(N2,m0),lam),-1); f3=add(ddt(P),scI(scal(N3,c0),lam),-1)
    return (f1,f2,f3),(N1,N2,N3),Q
Ks=(len(d['a'])-1)//2; a,v,P=[sym(d[x]) for x in 'avP']; lam=float(np.sqrt(d['m']*d['c']/float(m0*c0))) if 'm' in d else float(d['lam'])
ks=np.arange(-Ks,Ks+1); kk=np.arange(-K,K+1); D=2*K+1; dim=3*D+1
g=np.conj(2j*np.pi*ks*a)                           # phase functional: sum g_k (a_k - abar_k) = 0 (g fixed doubles)
def toep(s,cols,rows=kk):                         # matrix s_{i-k}
    H=len(s)//2; j=rows[:,None]-cols[None,:]+H; ok=(j>=0)&(j<len(s)); return np.where(ok,s[np.clip(j,0,len(s)-1)],0)
def symbols(lam,a,v,P,Q):
    m=float(m0);c=float(c0); sa,sP=shift(a),shift(P)
    aP=fl(mul(a,sP)); aa=fl(mul(a,sa)); vP=fl(mul(v,sP)); va=fl(mul(v,sa)); q=fl(Q); q2a=fl(add(Q,scal(a,Fr(2)),-1)); v2P=fl(add(v,scal(P,Fr(2)),-1)); p=fl(P)
    return dict(aa0=-lam*m*q2a,aaS=-lam*m*aP,aPS=-lam*m*aa,vaS=lam*m*vP,vv0=lam*m*q,vPS=lam*m*va,Pv0=-lam*c*p,PP0=-lam*c*v2P)
sg=lambda k:np.array([sig[int(x)%n][0]/ONE+1j*(sig[int(x)%n][1]/ONE) for x in k])
def DFcols(sy,cols,deriv=True,absval=False):      # absval: entrywise majorant (no cancellation), for the rounding error of the entries
    s=np.ones(len(cols)) if absval else sg(cols); C=len(cols); W=np.zeros((3*D,3*C),float if absval else complex)
    if absval: sy={k:np.abs(x) for k,x in sy.items()}
    W[:D,:C]=toep(sy['aa0'],cols)+toep(sy['aaS'],cols)*s; W[:D,2*C:]=toep(sy['aPS'],cols)*s
    W[D:2*D,:C]=toep(sy['vaS'],cols)*s; W[D:2*D,C:2*C]=toep(sy['vv0'],cols); W[D:2*D,2*C:]=toep(sy['vPS'],cols)*s
    W[2*D:,C:2*C]=toep(sy['Pv0'],cols); W[2*D:,2*C:]=toep(sy['PP0'],cols)
    if deriv: 
        i=np.arange(D)
        for b in range(3): W[b*D+i,b*C+i]+=2*np.pi*np.abs(kk) if absval else 2j*np.pi*kk
    return W
def cut(x,L):  # central part |k|<=L
    H=len(x)//2; return x[H-L:H+L+1] if H>=L else np.pad(x,L-H)
def build(lam,a_,v_,P_):
    f,N,Q=F(fx(lam),a_,v_,P_); sy=symbols(lam,a_,v_,P_,Q); W=np.zeros((dim,dim),complex); W[1:,1:]=DFcols(sy,kk)
    nl=[-float(m0)*fl(N[0]),-float(m0)*fl(N[1]),-float(c0)*fl(N[2])]
    W[1:,0]=np.r_[tuple(cut(x,K) for x in nl)]; W[0,1:1+D]=cut(g,K); return f,sy,nl,W
assert Ks<=K
print('Ks',Ks,'K',K,'dim',dim,flush=True)
aI,vI,PI=map(fromfl,(a,v,P)); f,sy,nl,W=build(lam,aI,vI,PI); print('build %.0fs'%(time.time()-T0),'res',[np.abs(fl(x)).sum() for x in f],flush=True)
A=np.linalg.inv(W); print('inv %.0fs'%(time.time()-T0),flush=True)
for it in range(5):                                # Newton refinement with the exact residual
    r=np.r_[0,cut(fl(f[0]),K),cut(fl(f[1]),K),cut(fl(f[2]),K)]; s=-A@r; lam+=s[0].real; Z=[x+cut(s[1+b*D:1+(b+1)*D],Ks) for b,x in enumerate((a,v,P))]; a,v,P=[sym(z) for z in Z]
    aI,vI,PI=map(fromfl,(a,v,P)); f,_,_=F(fx(lam),aI,vI,PI); print('  newton',it,'step %.2e res'%np.abs(s).sum(),['%.2e'%np.abs(fl(x)).sum() for x in f],flush=True)
    if np.abs(s).sum()<3e-13: break
ctl=float(sys.argv[6]) if len(sys.argv)>6 else 0.
if ctl: lam+=ctl; print('CONTROL: L shifted by',ctl)
else: np.savez('results/sol_%d.npz'%n,a=a,v=v,P=P,lam=lam)
f,sy,nl,W=build(lam,aI,vI,PI)
# --- bounds.  norm on (lam,a,v,P): sum of w_i * l^1 norms
infl=1+1e-8; gam=(8*dim+100)*u+2e-14             # covers complex matrix product rounding and the relative error of the matrix entries
best=None
Aabs=np.abs(A); res=np.r_[0,cut(fl(f[0]),K),cut(fl(f[1]),K),cut(fl(f[2]),K)]; Ar=np.abs(A@res)+gam*(Aabs@np.abs(res))+1e-30*Aabs.sum(1)
B=A@W; B*=-1; B[np.arange(dim),np.arange(dim)]+=1; Babs=np.abs(B); del B; Wm=np.abs(W); Wm[1:,1:]=DFcols(sy,kk,True,True); Babs+=gam*(Aabs@Wm+1); del W,Wm; print('B %.0fs'%(time.time()-T0),flush=True)
def blk(x): return np.array([x[0] if x.ndim==1 else 0]+[x[1+b*D:1+(b+1)*D].sum() for b in range(3)])
rowsum=lambda X:np.array([X[0]]+[X[1+b*D:1+(b+1)*D].sum(0) for b in range(3)])    # 4 x columns, unweighted l1 per component
RB=rowsum(Babs); del Babs; RA=rowsum(Aabs)
# tail rows |i|>K for columns |k|<=K and the lam column
names=dict(aa0=(0,0),aaS=(0,0),aPS=(0,2),vaS=(1,0),vv0=(1,1),vPS=(1,2),Pv0=(2,1),PP0=(2,2))
for nm,(ro,co) in names.items():
    s=np.abs(sy[nm]); H=len(s)//2; cs=np.r_[0,np.cumsum(s)]                      # sum_{i>K} s_{i-k} + sum_{i<-K} s_{i-k}
    up=np.array([cs[-1]-cs[min(max(K+1-k+H,0),len(s))] for k in kk]); lo=np.array([cs[min(max(-K-k+H,0),len(s))] for k in kk])
    RB[1+ro,1+co*D:1+(co+1)*D]+=(up+lo)/(2*np.pi*(K+1))*(1+1e-12)
for b in range(3): H=len(nl[b])//2; i=np.abs(np.arange(-H,H+1)); x=np.abs(nl[b]); RB[1+b,0]+=(x[i>K]/(2*np.pi*i[i>K])).sum()
# columns K<|k|<=K+band
band=max(len(sy[x])//2 for x in names); RT=[]
for lo_ in range(K+1,K+band+1,700):
    c1=np.arange(lo_,min(lo_+700,K+band+1)); cols=np.r_[-c1[::-1],c1]; Wc=DFcols(sy,cols,False); X=np.abs(A[:,1:]@Wc)+gam*(Aabs[:,1:]@DFcols(sy,cols,False,True)); R=rowsum(X); C=len(cols)
    for nm,(ro,co) in names.items(): R[1+ro,co*C:(co+1)*C]+=np.abs(sy[nm]).sum()/(2*np.pi*(K+1))*(1+1e-12)
    RT.append((R,C)); del X,Wc
print('tail %.0fs'%(time.time()-T0),flush=True)
far=np.zeros((4,3)); 
for nm,(ro,co) in names.items(): far[1+ro,co]+=np.abs(sy[nm]).sum()/(2*np.pi*(K+1))*(1+1e-12)
tailres=[(np.abs(fl(x))/(2*np.pi*np.maximum(np.abs(np.arange(-(len(x[0])//2),len(x[0])//2+1)),1)))[np.abs(np.arange(-(len(x[0])//2),len(x[0])//2+1))>K].sum() for x in f]
hat=[abs(lam)]+[np.abs(x).sum()*infl for x in (a,v,P)]
def bounds(w):
    w=np.array(w); Y=(w@np.r_[Ar[0],[Ar[1+b*D:1+(b+1)*D].sum() for b in range(3)]]+w[1:]@np.array(tailres))*infl+1e-22
    cw=np.r_[w[0],np.repeat(w[1:],D)]; z=[((w@RB)/cw).max()]
    for R,C in RT: z.append(((w@R)/np.repeat(w[1:],C)).max())
    z.append(((w@far)/w[1:]).max()); Z1=max(z)*infl
    al=[max((w@RA)[1+b*D:1+(b+1)*D].max(),w[1+b]/(2*np.pi*(K+1)))*infl for b in range(3)]
    m=float(m0)*(1+1e-12);c=float(c0)*(1+1e-12)
    def dN(l,a,v,P): return np.array([[m*(a*a*P+a*a),m*l*(2*a*P+2*a),0,m*l*a*a],[m*(1+P*a*v),m*l*P*v,m*l*P*a,m*l*a*v],[c*(P*v+P*P),0,c*l*P,c*l*(v+2*P)]])
    G=lambda r:(np.array(al)@((dN(*(np.array(hat)+r/w))-dN(*hat)))/w).max()*(1+1e-6)+1e-12
    return Y,Z1,al,G,z
cand=[]
for wa in (1.,):
  for w0 in (1.,10.,30.,100.,300.,1000.):
    for wv in (.3,1.,3.,10.):
        for wP in (3.,10.,30.,100.):
            Y,Z1,al,G,z=bounds([w0,wa,wv,wP]); cand.append((Z1,(w0,wa,wv,wP)))
cand.sort(); w=cand[0][1]; Y,Z1,al,G,z=bounds(w)
print('weights',w,'Y=%.3e Z1=%.4f'%(Y,Z1),'parts',[float('%.3g'%x) for x in z],'|A| cols',al)
ok=False
for r in 10.0**np.arange(-14,-3,.1):
    if Z1+G(r)<1 and Y+(Z1+G(r))*r<r: print('PROVED: unique zero within r=%.3e of the approximation (contraction %.4f)'%(r,Z1+G(r)));ok=True;break
if not ok: print('no radius works'); sys.exit(1)
# --- consequences: positivity, nonconstancy
s=lambda x:x.sum().real
print('a(0)=%.6f v(0)=%.6f P(0)=%.6f (errors < r), lam=%.15f'%(s(a),s(v),s(P),lam),' |a_1|=%.4f -> nonconstant'%abs(a[Ks+1]),'%.0fs'%(time.time()-T0))
# --- constants for explicit_rates.py: the same map with a small forcing g in L^2 on the right-hand side
R=1e-7; M=1<<16; con=dict(n=n,m0=str(m0),c0=str(c0),K=K,w=list(w),Y=float(Y),R=R,Z=float(Z1+G(R)),lam=lam)
for b,(nm,x) in enumerate(zip('avP',(a,v,P))):
    col=(np.array(w)@RA)[1+b*D:1+(b+1)*D]                       # weighted norms of the columns of the approximate inverse
    con['C_'+nm]=float(np.sqrt((col**2).sum()+2*(w[1+b]/(2*np.pi))**2/K)*infl)     # L^2 -> weighted l^1
    z=np.zeros(M,complex); z[ks%M]=x; y=np.fft.fft(z).real; e=(2*np.pi*np.abs(ks*x)).sum()/(2*M)+1e-9+R/w[1+b]
    con[nm]=[float(y.min()-e),float(y.max()+e)]
z=np.zeros(M,complex); q=fl(shift(mul(PI,aI))); j=np.arange(len(q))-len(q)//2; z[j%M]=q; y=np.fft.fft(z).real
e=(2*np.pi*np.abs(j*q)).sum()/(2*M)+1e-9+(hat[1]*R/w[3]+hat[3]*R/w[1]+R*R)*1.01; con['Pa']=[float(y.min()-e),float(y.max()+e)]
if not ctl: json.dump(con,open('results/constants_K%d.json'%K,'w'),indent=1)
print(con)

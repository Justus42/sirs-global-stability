"""Certificates for the orbit and the variational equation on [0, lam/n], SUB substeps, Taylor polynomials in s in [-1,1].
 orbit:  al=1/v, be=1/p:  al' = -M al(al - g_),  al be' = -Ch be (al be - 1),  g = al be,  _ = predecessor
 V = d(ln v, ln p)(s)/d(start):  X' = M(-al X + g_ (X_ + Y_)),  al Y' = Ch(-g Y - X)
usage: taylor.py SUB dx dv px pv threshold  -> defects, certSUB.pkl  (needs wave.npz)"""
import numpy as np, sys, pickle
from scipy.integrate import solve_ivp
z=np.load('wave.npz'); q0=z['q']; lam=float(z['lam']); n,m,c=200,39.9,.5694; wy=.05; TH=float(sys.argv[6])
SUB,dx,dv,px,pv=map(int,sys.argv[1:6]); H=lam/n/SUB/2; M=m*H; Ch=c*H
def F(t,y):
    X,Y=y[:n],y[n:2*n]; V=y[2*n:].reshape(2*n,2*n); a=np.exp(-X);b=np.exp(-Y); g=np.roll(a*b,1)
    return np.r_[m*(a-g),c*(b-1/a),(np.r_[m*(-a[:,None]*V[:n]+g[:,None]*np.roll(V[:n]+V[n:],1,0)),c*(-b[:,None]*V[n:]-V[:n]/a[:,None])]).ravel()]
s=solve_ivp(F,(0,lam/n),np.r_[q0,np.eye(2*n).ravel()],method='DOP853',rtol=1e-13,atol=1e-14,t_eval=[(2*k+1)*H for k in range(SUB)])
def conv(p,q,k): return sum(p[i]*q[k-i] for i in range(k+1))
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for a,x in enumerate(p):
        for b,y in enumerate(q): r[a+b]+=x*y
    return r
def add(*ps):
    r=[0]*max(map(len,ps))
    for p in ps:
        for a,x in enumerate(p): r[a]+=x
    return r
sc=lambda k,p:[k*x for x in p]; der=lambda p:[a*x for a,x in enumerate(p)][1:]; l1=lambda p:sum(map(abs,p))
ip=lambda a,p:[[int(x) for x in r] for r in np.rint(a*2.**p)]
w=np.r_[np.ones(n),np.full(n,wy)]; out=[]
for k in range(SUB):
    y=s.y[:,k]; al=[np.exp(-y[:n])]; v=[np.exp(y[:n])]; be=[np.exp(-y[n:2*n])]; g=[]
    V0=y[2*n:].reshape(2*n,2*n); X=[V0[:n]];Y=[V0[n:]]
    for d in range(max(dx,dv)):
        g.append(conv(al,be,d)); gm=[np.roll(t,1) for t in g]; one=1. if d==0 else 0.
        ab=[conv(be,v,d)]
        nal=-M*sum(al[i]*(al[d-i]-gm[d-i]) for i in range(d+1)); nv=M*(one-conv(v,gm,d))
        # be'=-C be(be-v)
        nbe=-Ch*sum(be[i]*(be[d-i]-v[d-i]) for i in range(d+1))
        nX=M*sum(-al[i][:,None]*X[d-i]+gm[i][:,None]*np.roll(X[d-i]+Y[d-i],1,0) for i in range(d+1)); nY=Ch*sum(-be[i][:,None]*Y[d-i]-v[i][:,None]*X[d-i] for i in range(d+1))
        for L,t in ((al,nal),(v,nv),(be,nbe),(X,nX),(Y,nY)): L.append(t/(d+1))
    D=max(dx,dv); g=[conv(al,be,d) for d in range(D+1)]
    A=ip(np.array(al)[:dx+1].T,px);B=ip(np.array(be)[:dx+1].T,px); S=1<<px; mh=round(M*S); ch=round(Ch*S)
    d1=max(l1(add(sc(S**3,der(A[j])),sc(mh,add(sc(S,mul(A[j],A[j])),sc(-1,mul(A[j],mul(A[j-1],B[j-1]))))))) for j in range(n))/2**(4*px)
    d2=max(l1(add(sc(S**2,mul(A[j],der(B[j]))),sc(ch,mul(B[j],mul(A[j],B[j]))),sc(-ch*S*S,B[j]))) for j in range(n))/2**(4*px)
    S=1<<pv; mv=round(M*S); cv=round(Ch*S); A2=ip(np.array(al)[:dv+1].T,pv); G2=ip(np.array(g)[:dv+1].T,pv)
    V=np.concatenate([np.array(X)[:dv+1],np.array(Y)[:dv+1]],1).transpose(1,2,0); V=np.where((np.abs(V).sum(2)>TH)[:,:,None],V,0); Vi=[ip(V[r],pv) for r in range(2*n)]
    rs=np.zeros(2*n); cnt=0
    for j in range(n):
        for l in range(2*n):
            x,yy,xm,ym=Vi[j][l],Vi[n+j][l],Vi[j-1][l],Vi[n+j-1][l]
            if any(x) or any(xm) or any(ym): rs[j]+=l1(add(sc(S*S,der(x)),sc(mv*1,mul(A2[j],x)),sc(-mv,mul(G2[j-1],add(xm,ym)))))*w[l]/w[j]; cnt+=1
            if any(x) or any(yy): rs[n+j]+=l1(add(sc(S,mul(A2[j],der(yy))),sc(cv,mul(G2[j],yy)),sc(cv*S,x)))*w[l]/w[n+j]; cnt+=1
    print('substep',k,'orbit defects %.1e %.1e  variational row sum %.1e  nonzero entries %d checks %d'%(d1,d2,rs.max()/2**(3*pv),sum(any(x) for r in Vi for x in r),cnt),flush=True)
    out.append(dict(A=A,B=B,mh=mh,ch=ch,A2=A2,G2=G2,Vi=Vi,mv=mv,cv=cv))
pickle.dump(out,open('cert%d.pkl'%SUB,'wb'))

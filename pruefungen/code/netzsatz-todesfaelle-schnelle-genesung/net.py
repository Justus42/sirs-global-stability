"""Networks. (a) V along true full orbits: the orbit leaving the infection-free state (unstable direction), filters carried as ODE states.
(b) simulation to the end from random starts, extreme rates. usage: net.py seed count orbit|end [noU]"""
import sys,numpy as np,warnings; warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
import city as C
rng=np.random.default_rng(int(sys.argv[1])); cnt=int(sys.argv[2]); mode=sys.argv[3]; noU=len(sys.argv)>4
h=C.h
def lifelong(rng):
    U=lambda w:np.exp(rng.uniform(-w,w)); c=dict(mu=U(2),al=U(2),ka=U(2),ga=U(2),de=0.,da=U(2),dy=U(2),et=U(2),nu=U(2),l=U(3)); r,rh,e=c['al']+c['ka']+c['da'],c['ga']+c['dy'],c['et']
    c.update(r=r,rh=rh,e=e,kind='C'); mu=c['mu']; a=1/(r+mu); y=c['al']*a/(rh+mu); c['Lam']=(mu+c['nu'])*c['l']+1; c['eq']=np.array([c['l'],a,y,(c['ka']*a+c['ga']*y+c['nu']*c['l'])/(e+mu)]); c['lam']=np.array([]); return c
def anycity(rng):
    """any rates with nu=0 or eta=0, about half of them satisfy (B), some (A); only simulated"""
    U=lambda w:np.exp(rng.uniform(-w,w)); d=rng.random()<.7; c=dict(mu=U(2),al=U(2),ka=U(2),ga=U(2),de=U(2),da=U(2)*d,dy=U(2)*d,et=0.,nu=0.,l=U(3))
    if rng.random()<.5: c['nu']=U(2)
    elif d: c['et']=U(2)
    r,rh,e=c['al']+c['ka']+c['da'],c['ga']+c['dy'],c['de']+c['et']; mu,l=c['mu'],c['l']; a=1/(r+mu); y=c['al']*a/(rh+mu); z=(c['ka']*a+c['ga']*y+c['nu']*l)/(e+mu)
    c.update(r=r,rh=rh,e=e,kind='A/B' if c['ka']*(r-rh)<=c['al']*c['ga'] or not d else 'other',Lam=(mu+c['nu'])*l+1-c['de']*z,eq=np.array([l,a,y,z]),lam=np.array([])); return c
def network(regs,p):
    n=int(rng.integers(1,6)); cs=[lifelong(rng) if (g:=rng.choice(regs,p=p))=='C' else anycity(rng) if g=='any' else C.city(rng,g) for _ in range(n)]
    tp=rng.integers(0,3); bA,bI=(np.exp(rng.normal(0,2,(n,n)))*(rng.random((n,n))<.7) for _ in range(2)); ring=np.roll(np.eye(n),1,1)*np.exp(rng.normal(0,1))
    if tp==0: bA*=0; bI+=ring      # only second stage infects
    elif tp==1: bA+=ring
    else: bA=bA*0; bI=bI*0; (bA if rng.random()<.5 else bI).__iadd__(ring)   # one-way ring
    tot=(bA+bI).sum(1,keepdims=True); bA/=tot; bI/=tot        # scaled J*=1 in every city: no loss, units per city
    T=(bA+bI).T; w,v=np.linalg.eig(T); cw=np.abs(v[:,np.argmin(abs(w-1))].real); cw/=cw.max(); q=cw@bI
    # physical sizes differ by city; the coupling matrices absorb this
    WA=bA/np.array([[c['l']] for c in cs])/np.array([c['eq'][1] for c in cs]); WI=bI/np.array([[c['l']] for c in cs])/np.array([c['eq'][2] for c in cs])
    return cs,WA,WI,cw,q
def flow(cs,WA,WI,off):
    n=len(cs)
    cnt_=[0]
    def f(t,u):
        cnt_[0]+=1
        if cnt_[0]>150000: raise TimeoutError
        a=u[[o+1 for o in off[:-1]]]; y=u[[o+2 for o in off[:-1]]]; F=WA@a+WI@y; out=np.empty_like(u)
        for i,c in enumerate(cs):
            st=u[off[i]:off[i+1]]; out[off[i]:off[i+1]]=C.rhs(c,st[None],st[0]*F[i])[0]
        return out
    return f
bad=0; worst=0; tot=0; vmin=9; far=0; big=0; kinds={}; maxup=0; deep=0; fall=0; undec=0
for it in range(cnt):
    cs,WA,WI,cw,q=network(['I','II','vacc','C','edgeI','edgeII','deadly'],[.25,.15,.15,.15,.1,.1,.1]) if mode=='orbit' else network(['I','II','vacc','C','any','deadly','mu0','many','few'],[.2,.15,.1,.05,.2,.1,.05,.1,.05])
    if mode=='end':
        for c in cs: c['lam']=np.array([])
    off=np.cumsum([0]+[4+len(c['lam']) for c in cs]); n=len(cs); f=flow(cs,WA,WI,off)
    for c in cs: kinds[c['kind']]=kinds.get(c['kind'],0)+1
    eq=np.concatenate([np.concatenate([c['eq'],np.full(len(c['lam']),1. if c['kind']=='II' else 1+c.get('eps',0))]) for c in cs])
    # infection-free state
    free=[]
    for c in cs:
        A=np.array([[-(c['mu']+c['nu']),c['de']],[c['nu'],-(c['e']+c['mu'])]]); x,z=np.linalg.solve(A,[-c['Lam'],0]); free.append(np.concatenate([[x,0,0,z],np.full(len(c['lam']),x/c['l'])]))
    free=np.concatenate(free)
    try:
     if mode=='orbit':
         N=len(free); Jm=np.zeros((N,N))
         for k in range(N):          # model is quadratic: central difference is exact up to rounding
             d=np.zeros(N); d[k]=max(eq[k],free[k],1e-12)*1e-3; Jm[:,k]=(f(0,free+d)-f(0,free-d))/(2*d[k])
         D=np.maximum(eq,free); w,v=np.linalg.eig(Jm*D/D[:,None]); k=np.argmax(w.real); lam=w[k].real; vec=v[:,k].real*D
         if abs(w[k].imag)>0 or lam<=0: far+=1; continue
         ia=[o+1 for o in off[:-1]]; vec*=np.sign(vec[ia].sum()); 
         if (vec[ia]<=0).any(): far+=1; continue
         amp=1e-7/np.max(abs(vec)/np.maximum(free,eq)); u0=free+amp*vec
         rate=max((c['r']+c['e']+c['rh']+c['mu']+c['nu']) for c in cs); T=60/lam+60/min(min(c['mu'],1/c['l']) if c['mu']<1/c['l'] else c['mu'] for c in cs)
         s=solve_ivp(f,(0,T),u0,method='LSODA',rtol=1e-10,atol=1e-80*np.minimum(eq,1))
         if not s.success: far+=1; continue
         Y=s.y.T
         if not (np.isfinite(Y).all() and (Y>0).all()): far+=1; print('   integrator left the positive region, skipped'); continue
         deep=max(deep,-np.log10((Y/eq).min()))
         # pick eps+varpi admissible: varpi < s_min/(1+eps) along this orbit
         V=np.zeros(len(Y)); dV=np.zeros(len(Y)); size=np.ones(len(Y))
         a=Y[:,[o+1 for o in off[:-1]]]; y=Y[:,[o+2 for o in off[:-1]]]; F=a@WA.T+y@WI.T
         for i,c in enumerate(cs):
             st=Y[:,off[i]:off[i+1]]; J=st[:,0]*F[:,i]; dt=C.rhs(c,st,J); e=c['eq']; g=np.array([cw[i],cw[i],q[i]/((c['rh']+c['mu'])*e[2])]); r3=st[:,:3]/e[:3]
             V+=(g*e[:3]*h(r3)).sum(1); p=g*(1-1/r3)*dt[:,:3]; dV+=p.sum(1); size+=abs(p).sum(1)
             if c['kind']!='C' and not noU:
                 vp=np.full(len(st),.99*min(1,r3[:,0].min()/(1+c.get('eps',0)))); hh=1e-30
                 U,_=C.Ufun(c,st+1j*hh*dt,vp); V+=cw[i]*U.real; dV+=cw[i]*U.imag/hh; size+=cw[i]*(abs(U.imag/hh)+abs(U.real)*0)
         r=dV/size; tot+=len(r); worst=max(worst,r.max()); bad+=(r>1e-7).any(); vmin=min(vmin,V.min()); maxup=max(maxup,(np.diff(V)/(1+V[:-1])).max()); big=max(big,abs(Y[-1]/eq-1).max())
     else:
         u0=np.concatenate([c['eq']*np.exp(rng.normal(0,3,4)) for c in cs]); slow=min(min(c['mu'],c['mu']+c['nu']) for c in cs)
         T=1e3/slow+1e4*max(c['l'] for c in cs)+1e3
         g=lambda t,w:f(t,eq*np.exp(np.clip(w,-600,600)))/(eq*np.exp(np.clip(w,-600,600)))     # logarithms: no false extinction by rounding
         s=solve_ivp(f,(0,T),u0,method='LSODA',rtol=1e-9,atol=1e-80*np.minimum(eq,1)); Z=s.y/eq[:,None]; dist=abs(Z[:,-1]-1).max()
         if not (s.success and dist<1e-3 and (Z>0).all()):
             fall+=1; s=solve_ivp(g,(0,T),np.log(u0/eq),method='LSODA',rtol=1e-8,atol=1e-10); Z=np.exp(s.y); dist=abs(Z[:,-1]-1).max()
         deep=max(deep,-np.log10(Z.min())); ok=s.success and dist<1e-3; bad+=not ok; tot+=1
         if ok: worst=max(worst,dist)
         else: print('   not at equilibrium:',s.success,'%.2e'%dist,[(c['kind'],'%.1e'%c['mu'],'%.1e'%c['l']) for c in cs])
    except TimeoutError: undec+=1
print(mode,'noU' if noU else '','seed',sys.argv[1],'networks',cnt,'skipped',far,'cities',kinds,'points',tot,'| bad networks',bad,'| largest V\' (normalised) or distance %.1e'%worst,'| smallest V %.1e'%vmin,'| largest rise of V between steps %.1e'%maxup,'| end distance %.1e'%big,'| deepest trough 1e-%.0f'%deep,'| second solver used',fall,'| step limit reached, undecided',undec,flush=True)

"""Attack on R >= 0 and on V' <= 0 (V' taken directly from the model equations), with local optimisation.

Usage: python3 attack.py R | A | B | C | C-outside | B-no-k | C-no-k   (the last three are positive controls)
C-outside: networks violating (K) whose weights are still positive."""
import numpy as np, sys
from scipy.optimize import minimize
np.seterr(all='ignore'); rng=np.random.default_rng(1)
def h(r): 
    t=r-1; return np.where(np.abs(t)<1e-4,t*t/2-t**3/3+t**4/4,t-np.log(r))
def soft(v): e=np.exp(np.clip(v-np.max(v,axis=0),-300,0)); return e/e.sum(0)
# --- 1) R with free x*,a*,y*,z*,p and q = fac*theta (worst case under (K): fac = 1)
def ratio_R(P,fac,qmin=0.):
    xs,as_,ys,zs=soft(P[:4]); x,a,y,z=soft(P[:4]+P[4:8])
    M=as_+ys; t0=as_/M; p=t0/(1+np.exp(-P[8])); th=t0-p; q=np.minimum(1,fac*th+qmin)
    s,e,v,u=x/xs,a/as_,y/ys,z/zs; rho,tau=e/v,v/u
    R=q*h(rho)+(a+y+z)*(h(u/s)+h(1/u))+x*h(1/s)-th*M*(rho-1)*(tau-1)
    scale=q*h(rho)+(a+y+z)*(h(u/s)+h(1/u))+x*h(1/s)+abs(th*M*(rho-1)*(tau-1))
    return R/(scale+1e-300)
def search(fac,N=4000,polish=150):
    best=1
    for sig in (0.01,0.1,1,3,8):
        P=np.concatenate([rng.normal(0,rng.choice([1,4,10],size=N),(4,N)),rng.normal(0,sig,(4,N)),rng.normal(0,8,(1,N))])
        with np.errstate(all='ignore'): w=ratio_R(P,fac)
        w=np.where(np.isfinite(w),w,1); idx=np.argsort(w)[:polish//5]
        for i in idx:
            with np.errstate(all='ignore'):
                f=lambda q:(lambda r:r if np.isfinite(r) and np.max(np.abs(q))<40 and np.max(np.abs(q[4:8]-q[4]))>1e-2 else 1.)(float(ratio_R(q[:,None],fac)[0]))
                r=minimize(f,P[:,i],method='Nelder-Mead',options=dict(maxiter=4000,maxfev=4000,xatol=1e-9,fatol=1e-13))
            best=min(best,r.fun)
    return best
# --- 2) V' directly from the model
def balance(m):
    n=len(m); A=m.T-np.diag(m.sum(1)); A[-1]=1; b=np.zeros(n); b[-1]=1; return np.linalg.solve(A,b)
def network(mod,n,K):
    while True:
        lr=lambda lo=-3,hi=3:10**rng.uniform(lo,hi,n)
        al,ga,de,mu,ka=lr(),lr(),lr(),lr(),lr()
        if rng.random()<.3: mu=np.zeros(n)
        if mod!='C': ka=np.zeros(n)
        W=lambda d:(rng.random((n,n))<d)*10**rng.uniform(-3,3,(n,n))
        WI=W(.5)+np.roll(np.eye(n),1,1)*10**rng.uniform(-3,3); WA=W(.5) if mod=='C' else np.zeros((n,n))
        if mod=='A': a=np.zeros(n); y=np.ones(n); z=ga*y/(de+mu)
        else: a=np.ones(n); y=al*a/(ga+mu); z=(ka*a+ga*y)/(de+mu)
        t=1/(1+10**rng.uniform(-3,3,n))/(a+y+z); a,y,z=a*t,y*t,z*t; x=1-a-y-z
        if x.min()<=1e-9: continue
        r=al+ka+mu; inflow=(ga+mu)*y if mod=='A' else r*a
        s=inflow/(x*(WA@a+WI@y)); WA=WA*s[:,None]; WI=WI*s[:,None]
        bA=x[:,None]*WA*a; bI=x[:,None]*WI*y; c=balance(bA+bI); c=c/c.max()
        if c.min()<=0: continue
        bA*=c[:,None]; bI*=c[:,None]; B=(bA+bI).sum(1); q=bI.sum(0)/B; D=c*de*z; M=a+y
        k=np.zeros(n) if mod=='A' else a-ka*a/(ka*a+ga*y)*M; th=k/M
        if mod=='C' and K!=bool(np.all((th>=0)&(th<=q))): continue
        if (q*B+D*k).min()<=0: continue
        return dict(mod=mod,al=al,ga=ga,de=de,mu=mu,ka=ka,WA=WA,WI=WI,x=x,a=a,y=y,z=z,c=c,B=B,q=q,D=D,M=M,k=k,r=r)
def dV(N,P,with_k=True):               # P: (Z,4,n) log deviations; returns V'/sum|terms|
    g=N; st=[g['x'],g['a'],g['y'],g['z']]
    E=np.exp(P); X,A,Y,Z=[E[:,i]*st[i] for i in range(4)]; S=X+A+Y+Z; X,A,Y,Z=X/S,A/S,Y/S,Z/S
    f=A@g['WA'].T+Y@g['WI'].T
    dx=[g['mu']*(1-X),g['de']*Z,-X*f]; wx=g['c']*(1-g['x']/X)
    T=[wx*d for d in dx]
    if g['mod']=='A':
        wy=g['c']*(1-g['y']/Y); T+=[wy*X*f,-wy*(g['ga']+g['mu'])*Y]
        wz=g['c']*g['de']*g['y']/(g['de']+g['mu'])*(1-g['z']/Z)
    else:
        wa=g['c']*(1-g['a']/A); T+=[wa*X*f,-wa*g['r']*A]
        k=g['k'] if with_k else 0
        wy=(g['q']*g['B']+g['D']*k)/((g['ga']+g['mu'])*g['y'])*(1-g['y']/Y); T+=[wy*g['al']*A,-wy*(g['ga']+g['mu'])*Y]
        wz=g['D']*g['M']/((g['de']+g['mu'])*g['z'])*(1-g['z']/Z)
    T+=[wz*(g['ka']*A+g['ga']*Y),-wz*(g['de']+g['mu'])*Z]
    T=np.array(T); return T.sum((0,2))/np.abs(T).sum((0,2))
def run(mod,K,count=500,Z=3000,with_k=True):
    mx=-1;tr=0;nt=0
    for _ in range(count):
        n=rng.integers(1,6); N=network(mod,n,K)
        sig=10**rng.uniform(-1.5,1.2,(Z,1,1)); P=rng.normal(size=(Z,4,n))*sig
        P=P*(rng.random((Z,4,n))<.7)
        P[(np.ptp(P,axis=1)).max(1)<1e-3]+=np.array([.1,0,0,0])[:,None]
        w=dV(N,P,with_k); i=np.argmax(w)
        fu=lambda p:-dV(N,p.reshape(1,4,n),with_k)[0] if np.abs(p).max()<25 and np.ptp(p.reshape(4,n),axis=0).max()>1e-2 else 1.
        if _%10==0:
            r=minimize(fu,P[i].ravel(),method='Nelder-Mead',options=dict(maxiter=600,maxfev=600)); w=np.append(w,-r.fun)
        tr+=int((w>1e-10).sum()); nt+=int((w>1e-10).any()); mx=max(mx,w.max())
    print(f'{mod} (K)={K} with k={with_k}: largest V\'/sum|terms| = {mx:.2e}; states > 1e-10: {tr}; networks: {nt}/{count}',flush=True)
if __name__=='__main__':
    what=sys.argv[1]
    if what=='R':
        for fac in (1.0,0.9,1/3): print(f'min R/sum|terms|, q={fac:.2f}*theta: {search(fac,N=2000,polish=50):.3e}',flush=True)
    else: run(what[0],what!='C-outside',with_k=not what.endswith('no-k'))

"""Random one-population runs of the limit system: protected phase zeta0 ~ mixture of exponentials (hazard non-increasing), then susceptibility g(a) rising gradually.
lambda-bar arbitrary (bumps), R0 random. Reports share not settled. Classes: concave (g concave), jump0 (g=1), flat (g=0 at first: positive control)."""
import numpy as np, sys
from multiprocessing import Pool
def one(a):
    cls,seed=a; r=np.random.default_rng(seed); dt=.01
    m=r.integers(1,3); h=np.exp(r.uniform(-.5,3,m)); q=r.dirichlet(np.ones(m)) # protected phase
    if cls=='concave':
        k=r.integers(1,4); dl=np.exp(r.uniform(-1,2,k)); c=r.dirichlet(np.ones(k)); g=lambda x:1-(c*np.exp(-np.outer(x,dl))).sum(1); T=(c/dl).sum()
    elif cls=='jump0': g=lambda x:np.ones_like(x); T=0
    else:
        s=r.uniform(.5,3); w=r.uniform(.05,.5); g=lambda x:np.clip((x-s)/w,0,1); T=s
    T+=(q/h).sum(); R0=1+np.exp(r.uniform(-2,3.5))
    d=np.exp(r.uniform(-2.5,1))*T; sd=d*np.exp(r.uniform(-3.5,-.5)); sd=max(sd,3*dt)
    x=np.arange(1,int((d+5*sd)/dt)+1)*dt; lam=np.exp(-(x-d)**2/2/sd**2)
    if r.random()<.4: d2=d*r.uniform(.1,1); lam=lam+r.random()*np.exp(-(x-d2)**2/2/max(sd/2,2*dt)**2)
    lam*=R0/lam.sum()/dt; L=len(lam)
    A=max(4.,min(20,8*T)); n=int(A/dt); ag=(np.arange(n)+.5)*dt; G=g(ag); C=np.cumsum(G)*dt-G*dt/2
    cyc=lambda f:(q/h).sum()+np.exp(-f*C).sum()*dt+np.exp(-f*C[-1])/f/G[-1]
    lo,hi=1e-9,1e4
    for _ in range(100):
        f=(lo*hi)**.5
        if 1/cyc(f)/f>1/R0: lo=f
        else: hi=f
    J0=1/cyc(f); amp=r.choice([.3,1.]); per=d/r.integers(1,3)
    hist=np.maximum(J0*(1+amp*np.sin(2*np.pi*np.arange(L)*dt/per)),0)
    P0=J0*q/h; pop=J0*np.exp(-f*C)*dt; old=max(0,1-P0.sum()-pop.sum())
    N=int(max(60*d,25*T,20)/dt); N=min(N,40000); out=np.empty(N); buf=np.concatenate([hist,np.zeros(N)]); eh=np.exp(-h*dt); rl=lam[::-1]*dt
    for i in range(N):
        F=rl@buf[i:i+L]
        l=pop*-np.expm1(-G*F*dt); lo_=old*-np.expm1(-G[-1]*F*dt); new=l.sum()+lo_
        pop-=l; old+=pop[-1]-lo_; inflow=(P0*(1-eh)).sum(); P0=P0*eh+new*q; pop[1:]=pop[:-1]; pop[0]=inflow
        buf[i+L]=new/dt; out[i]=F
    def am(u,v): z=out[int(N*u):int(N*v)]; return (z.max()-z.min())/f
    return cls,seed,am(.45,.6),am(.85,1),R0,d,sd
if __name__=='__main__':
    import warnings; warnings.filterwarnings('ignore')
    M=int(sys.argv[1]); jobs=[(c,s) for s in range(M) for c in ('concave','jump0','flat')]
    with Pool(4) as p: R=p.map(one,jobs,chunksize=2)
    for c in ('concave','jump0','flat'):
        X=np.array([r[1:] for r in R if r[0]==c]); ns=(X[:,2]>1e-3)&(X[:,2]>.8*X[:,1])
        print(c,'runs',len(X),'end amplitude<1e-3:',(X[:,2]<1e-3).sum(),'still swinging, shrinking:',((X[:,2]>=1e-3)&~ns).sum(),'not shrinking:',ns.sum(), 'seeds',X[ns][:6,0].astype(int))

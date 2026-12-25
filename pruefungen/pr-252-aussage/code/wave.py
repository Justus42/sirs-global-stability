"""Nonlinear search in the original equations, independent of the conversion.
One city, relative force f(t) > 0 of period 1.  Given f, the 4 equations are linear.  e(t) = A(t)/A*, state * = equilibrium
for f = 1.  A city function of the type used for the theorem forces mean h(e) <= mean h(f), h(q)=q-1-ln q.
D = mean h(e) - mean h(f) > 0 is a counterexample candidate.  Objective D/mean (ln e - ln f)^2, so that e = f is no attractor.
Implicit Euler with N steps; the best point is recomputed with 8 N steps.  Class 'control' (mA=mI=0<mR) must give D > 0."""
import numpy as np, sys, time, warnings; warnings.filterwarnings('ignore'); import cma
seed,mode,secs=int(sys.argv[1]),sys.argv[2],float(sys.argv[3]); rng=np.random.default_rng(seed)
K=12; LIM=13.
def par(v):
    v=np.atleast_2d(v); q=np.exp(np.clip(v[:,:10],-LIM,LIM)).T
    al,ka,ga,de,nu,mu,F,m1,m2,dZ=q; z=0*al; p=1/(1+np.exp(-v[:,10]))
    if mode in('covered','milder','open'): dA,dY=dZ+m1,dZ+m2
    elif mode=='edge': dA,dY=dZ,dZ
    elif mode=='I0': dA,dY,ga=dZ+m1,dZ+m2,z
    elif mode=='control': dA,dY=z,z
    elif mode.startswith('theta'): dA=dY=float(mode[5:])*dZ
    elif mode=='onlyA': dA,dY=dZ+m1,z
    elif mode=='onlyI': dA,dY=z,dZ+m2
    return al,ka,ga,de,nu,mu,F,dA,dY,dZ,p,v[:,11:]
def D(v,mult=1,N=96):
    al,ka,ga,de,nu,mu,F,dA,dY,dZ,p,u=par(v); B=len(al); n=N*mult; h=1/n
    # force: log f piecewise linear and periodic through K nodes
    t=(np.arange(n)+1)/n*K; i=np.floor(t).astype(int); w=t-i; u=np.clip(u,-9,9)
    f=np.exp(u[:,i%K]*(1-w)+u[:,(i+1)%K]*w)
    def M(f):
        m=np.zeros(f.shape+(4,4)); g=(F[:,None]*f); o=np.ones_like(f)
        c=lambda a:a[:,None]*o
        m[...,0,0]=-(g+c(mu+nu)); m[...,0,3]=c(de); m[...,1,0]=g; m[...,1,1]=-c(al+ka+mu+dA)
        m[...,2,1]=c(al); m[...,2,2]=-c(ga+mu+dY)
        m[...,3,0]=c(nu); m[...,3,1]=c(ka); m[...,3,2]=c(ga); m[...,3,3]=-c(de+mu+dZ); return m
    b=np.stack([1-p,0*p,0*p,p],-1)*mu[:,None]
    Ae=np.linalg.solve(-M(np.ones((B,1)))[:,0],b[...,None])[:,1,0]
    P=np.linalg.inv(np.eye(4)-h*M(f)); X=np.tile(np.eye(4),(B,1,1)); c=np.zeros((B,4,1)); hb=h*b[...,None]
    for k in range(n): X=P[:,k]@X; c=P[:,k]@(c+hb)
    s=np.linalg.solve(np.eye(4)-X,c); e=np.empty((B,n))
    for k in range(n): s=P[:,k]@(s+hb); e[:,k]=s[:,1,0]/Ae
    H=lambda q:(q-1-np.log(q)).mean(1)
    he,hf=H(e),H(f); r=(he-hf)/np.maximum(((np.log(e)-np.log(f))**2).mean(1),.05)
    r=r-np.maximum(0,.05-((np.log(e)-np.log(f))**2).mean(1))*20   # e = f (trivial) is penalised
    r=np.where(np.isfinite(r)&(e.min(1)>0),r,-1.); return r,he,hf
def pen(v):
    al,ka,ga,de,nu,mu,F,dA,dY,dZ,p,u=par(v)
    if mode not in('covered','edge'): return 0*al
    s=ka*(ga+dY)+al*ga; k=np.maximum(s-ka*(al+ka+dA),s-ka*(de+dZ))
    return np.where(k>=0,0,1+np.minimum(-k/(s+1e-300),5))
t0=time.time(); best=(-9,None); runs=0; res=[]
while time.time()-t0<secs:
    v=np.hstack([rng.uniform(-8,8,(1500,10)),rng.normal(0,2,(1500,1)),rng.normal(0,2,(1500,K))])
    if len(sys.argv)>4 and runs%2==0:   # start in the regime of SATZ.md 7b (city M), rescaled to moderate rates
        q0=np.log(np.array([1,1e3,1e3,1e5,6e3,1e-3,1e3,1e-3,1e-3,4e2]))
        v[:,:10]=q0+rng.normal(0,1.5,(1500,10)); v[:,6]=rng.uniform(0,13,1500); v[:,10]=-8
    if len(sys.argv)>4 and sys.argv[4]!='near':   # start at the violation found in the control class
        v=np.load(sys.argv[4])+rng.normal(0,rng.choice([.1,.5,1.5]),(1500,11+K)); v[:,7:9]=rng.uniform(-13,8,(1500,2))
    s=D(v)[0]-pen(v); v0=v[s.argmax()]
    es=cma.CMAEvolutionStrategy(v0,1.5,dict(popsize=40,verbose=-9,seed=int(rng.integers(1,1e8)),maxiter=350))
    while not es.stop() and time.time()-t0<secs:
        X=np.array(es.ask()); es.tell(X,list(pen(X)-D(X)[0]))
    runs+=1; x=es.result.xbest
    if x is None: continue
    val=(D(x)[0]-pen(x))[0]; res.append(val)
    if val>best[0]: best=(val,x)
r,he,hf=D(best[1],8)
names='al ka ga de nu mu F dA dY dZ p'.split(); q=par(best[1])
print(f'{mode} seed {seed}: runs {runs}, best normalised D {best[0]:.5g}; with 8x finer steps {r[0]:.5g} (h(e) {he[0]:.4g}, h(f) {hf[0]:.4g}); violations {sum(x>1e-4 for x in res)}')
np.save(f'best_{mode}_{seed}.npy',best[1]); print('   ',' '.join(f'{a}={float(b[0]):.3g}' for a,b in zip(names,q)))

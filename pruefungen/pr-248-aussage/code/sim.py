# Independent plausibility run: random networks incl. edge rates, own right-hand side written from the prose.
import numpy as np
from scipy.integrate import solve_ivp
rng=np.random.default_rng(251225)
def rhs(t,s,W,g,d1,d2,m):
    n=len(g); x,y,a,b=s.reshape(4,n); f=W@y
    return np.concatenate([m*(1-x)+d2*b-x*f, x*f-(g+m)*y, g*y-(d1+m)*a, d1*a-(d2+m)*b])
def endemic(W,g,d1,d2,m):
    # fixed point via y = x f/r, x = 1-k*y, k=1+z1/y+z2/y
    r=g+m; k1=g/(d1+m); k2=d1*k1/(d2+m); k=1+k1+k2; y=1/k
    for _ in range(200000):
        f=W@y; yn=f/(r+k*f)
        if np.max(abs(yn-y))<1e-15: break
        y=yn
    return np.concatenate([1-k*y,y,k1*y,k2*k1*0+ (d1*k1/(d2+m))*y])
bad=0; cnt={'R0>1':0,'R0<=1':0}; worst=0
for case in range(120):
    n=int(rng.integers(1,5)); W=10**rng.uniform(-1.5,1,(n,n))
    if n>1:  # sparse ring + random edges
        mask=rng.random((n,n))<.4
        for i in range(n): mask[i,(i+1)%n]=True
        W=W*mask
    g,d1,d2,m=(10**rng.uniform(-1,1,n) for _ in range(4))
    kind=rng.integers(0,3,n)          # 0: both, 1: no births, 2: lifelong second stage
    m=np.where(kind==1,0,m); d2=np.where(kind==2,0,d2)
    R=max(abs(np.linalg.eigvals(W/(g+m)))); target=rng.choice([.5,.9,1.2,2,5,20]); W=W*target/R
    e=endemic(W,g,d1,d2,m) if target>1 else np.concatenate([np.ones(n),np.zeros(3*n)])
    assert np.max(abs(rhs(0,e,W,g,d1,d2,m)))<1e-9 and e.min()>=-1e-12
    for st in range(3):
        p=rng.dirichlet([.3]*4,n).T.copy()
        if st==0: # near y=0, infection in one city, everybody else in second stage
            p=np.zeros((4,n)); p[3]=1; p[1,0]=1e-6; p[3,0]-=1e-6
        slow=min(np.min(d2+m),np.min(g+m),np.min(d1+m))
        s=solve_ivp(rhs,(0,600/slow),p.ravel(),'LSODA',None,rtol=1e-9,atol=1e-13,args=(W,g,d1,d2,m)) if False else solve_ivp(rhs,(0,600/slow),p.ravel(),method='LSODA',rtol=1e-9,atol=1e-13,args=(W,g,d1,d2,m))
        err=np.max(abs(s.y[:,-1]-e)); worst=max(worst,err); cnt['R0>1' if target>1 else 'R0<=1']+=1
        if err>1e-5 or s.y.min()<-1e-7: bad+=1; print('BAD',case,st,n,target,err,s.y.min())
print(cnt,'bad',bad,'worst end distance',worst)
# positive control: delta2=mu=0 in one city (assumption violated) must NOT reach x=1 for R0<1
s=solve_ivp(rhs,(0,1e4),[.5,.2,.1,.2],method='LSODA',rtol=1e-9,atol=1e-13,args=(np.array([[.5]]),*(np.array([v]) for v in(1.,1.,0.,0.))))
print('control delta2=mu=0: end state',s.y[:,-1].round(4))

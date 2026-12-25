# R0 = 1 exactly (up to rounding): decay is only algebraic, so check y ~ C/t, i.e. t*max(y) levels off.
import re,numpy as np
src=open('sim.py').read(); exec(src[:src.index('def endemic')])
rng=np.random.default_rng(1); 
for case in range(6):
    n=int(rng.integers(1,4)); W=10**rng.uniform(-1,1,(n,n)); g,d1,d2,m=(10**rng.uniform(-.5,.5,n) for _ in range(4))
    k=rng.integers(0,3,n); m=np.where(k==1,0,m); d2=np.where(k==2,0,d2); W/=max(abs(np.linalg.eigvals(W/(g+m))))
    p=rng.dirichlet([1]*4,n).T.ravel()
    s=solve_ivp(rhs,(0,1e5),p,method='LSODA',rtol=1e-10,atol=1e-14,args=(W,g,d1,d2,m),t_eval=[1e3,1e4,1e5])
    print(n,k,'t*max(1-x):',(s.t*(1-s.y[:n]).max(0)).round(4))

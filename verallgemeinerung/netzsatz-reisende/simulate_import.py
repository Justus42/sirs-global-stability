"""Random networks (possibly reducible) with forced infection from outside, infected and immune arrivals: do three
different starts end in the same state? Usage: simulate_import.py SEED"""
import numpy as np, sys
from scipy.integrate import solve_ivp
rng=np.random.default_rng(int(sys.argv[1])); bad=0; worst=0; cnt=0
for t in range(60):
    n=rng.integers(1,5); r=lambda s=1.5:np.exp(rng.normal(0,s,n))
    al,ka,ga,de,nu,mu=r(),r(),r(),r(1)*.5,r()*(rng.random()<.7),r(1)*.5
    WA=np.exp(rng.normal(0,1.2,(n,n)))*(rng.random((n,n))<.5); WI=np.exp(rng.normal(0,1.2,(n,n)))*(rng.random((n,n))<.6)
    q=rng.dirichlet([1,1,.3,.3],n); p,ea,ey=q[:,1],q[:,2]*(rng.random(n)<.5),q[:,3]*(rng.random(n)<.5); h=np.exp(rng.normal(-3,1,n))   # h>0 everywhere: network may be reducible
    def F(t,u):
        x,a,y,z=u.reshape(4,n); f=h+WA@a+WI@y
        return np.r_[mu*(1-p-ea-ey)-(mu+nu)*x+de*z-x*f, mu*ea+x*f-(al+ka+mu)*a, mu*ey+al*a-(ga+mu)*y, mu*p+ka*a+ga*y+nu*x-(de+mu)*z]
    e=[]; Tm=60/min((de+mu).min(),(ga+mu).min(),(al+ka+mu).min())
    for s in range(3):
        u0=rng.dirichlet([.3]*4,n).T.ravel(); so=solve_ivp(F,(0,Tm),u0,method='LSODA',rtol=1e-9,atol=1e-12); e.append(so.y[:,-1])
    dmax=max(abs(e[0]-e[1]).max(),abs(e[0]-e[2]).max()); worst=max(worst,dmax,abs(F(0,e[0])).max()); cnt+=1; bad+=dmax>1e-6
print('networks',cnt,'different limits',bad,'worst',worst)

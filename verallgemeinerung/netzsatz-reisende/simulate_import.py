"""Random networks (possibly reducible) with forced infection from outside, infected and immune arrivals: do three
different starts end in the same state? Usage: simulate_import.py SEED [one]
With "one": the only source of infection from outside is a force h in a single city, every network is strongly
connected, and R0 without import may lie below or above 1. Control there: the same networks with h = 0 and a start
without infected people end elsewhere whenever R0 > 1."""
import numpy as np, sys
from scipy.integrate import solve_ivp
one=len(sys.argv)>2; rng=np.random.default_rng(int(sys.argv[1])+100*one); ctrl=slow=0; bad=0; worst=0; cnt=0
for t in range(60):
    n=rng.integers(1,5); r=lambda s=1.5:np.exp(rng.normal(0,s,n))
    al,ka,ga,de,nu,mu=r(),r(),r(),r(1)*.5,r()*(rng.random()<.7),r(1)*.5
    WA=np.exp(rng.normal(0,1.2,(n,n)))*(rng.random((n,n))<.5); WI=np.exp(rng.normal(0,1.2,(n,n)))*(rng.random((n,n))<.6)
    q=rng.dirichlet([1,1,.3,.3],n); p,ea,ey=q[:,1],q[:,2]*(rng.random(n)<.5),q[:,3]*(rng.random(n)<.5); h=np.exp(rng.normal(-3,1,n))   # h>0 everywhere: network may be reducible
    if one:
        ea=ey=np.zeros(n); h=np.where(np.arange(n)==rng.integers(n),10**rng.uniform(-6,-1),0); WI=WI+.05*np.roll(np.eye(n),1,0)
    def F(t,u):
        x,a,y,z=u.reshape(4,n); f=h+WA@a+WI@y
        return np.r_[mu*(1-p-ea-ey)-(mu+nu)*x+de*z-x*f, mu*ea+x*f-(al+ka+mu)*a, mu*ey+al*a-(ga+mu)*y, mu*p+ka*a+ga*y+nu*x-(de+mu)*z]
    e=[]; S=[]; Tm=(400 if one else 60)/min((de+mu).min(),(ga+mu).min(),(al+ka+mu).min())
    for s in range(3):
        u0=rng.dirichlet([.3]*4,n).T.ravel()
        if one and s==0: u0[n:3*n]=0; u0[3*n:]=1-u0[:n]
        S.append(u0); so=solve_ivp(F,(0,Tm),u0,method='LSODA',rtol=1e-9,atol=1e-12); e.append(so.y[:,-1] if so.success else np.nan*so.y[:,-1])   # a failed run counts as different
    dist=lambda e:np.max(np.abs([e[0]-e[1],e[0]-e[2]])); dmax=dist(e)
    if one and not dmax<=1e-6:   # R0 close to 1 is slow: 16 times as long
        slow+=1; e=[solve_ivp(F,(0,16*Tm),u,method='LSODA',rtol=1e-10,atol=1e-14).y[:,-1] for u in S]; dmax=dist(e)
    worst=max(worst,dmax,abs(F(0,e[0])).max()); cnt+=1; bad+=not dmax<=1e-6
    if one:
        h=0*h; g=[solve_ivp(F,(0,Tm),u,method='LSODA',rtol=1e-9,atol=1e-12).y[:,-1] for u in (np.r_[u0[:n],0*u0[n:3*n],1-u0[:n]],u0)]; ctrl+=abs(g[0]-g[1]).max()>1e-6
print('networks',cnt,'different limits',bad,'worst',worst,*(['needed 16 times as long',slow,'control h=0, different limits',ctrl] if one else []))

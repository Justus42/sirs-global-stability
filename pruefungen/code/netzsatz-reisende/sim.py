"""Global behaviour at the edges. Several starts per network (among them: nobody infected, everybody infected, nobody
susceptible), end states compared with the equilibrium from two monotone iterations (from below, from above).
Usage: sim.py SEED"""
import numpy as np, sys
from scipy.integrate import solve_ivp
from common import Net
rng=np.random.default_rng(int(sys.argv[1]))
def make(kind):
    n=rng.integers(1,5); r=lambda s=1.2:np.exp(rng.normal(0,s,n)); al,ka,ga,de,nu,mu=r(),r()*(rng.random(n)<.8),r(),r(1.)*.4,r()*(rng.random(n)<.6),r(1.)*.4
    WA=np.exp(rng.normal(0,1,(n,n)))*(rng.random((n,n))<.5); WI=np.exp(rng.normal(0,1,(n,n)))*(rng.random((n,n))<.5); cyc=np.eye(n)[np.r_[1:n,0]]; WI=WI+.3*cyc   # irreducible
    p=rng.random(n); h=np.zeros(n); ea=ey=np.zeros(n); i=rng.integers(n)
    if kind=='all newborns vaccinated': p=np.ones(n); h=np.exp(rng.normal(-3,1,n))
    if kind=='h in one city': h[i]=.01
    if kind=='tiny h, one city': h[i]=1e-8
    if kind=='infected arrivals, one city': p=p*.5; ea=ea.copy(); ea[i]=.3*(1-p[i])
    if kind=='all arrivals infected': i=0; p=np.where(np.arange(n)==i,0,p*.5); ea=ea.copy(); ea[i]=1.
    if kind=='tiny h, R0 = 1': h[i]=1e-6
    N=Net(al,ka,ga,de,nu,mu,WA,WI,p,ea,ey,h); R=N.R0()
    t={'tiny h, R0 = 1':1/R,'tiny h, one city':rng.uniform(.5,3)/R}.get(kind,rng.uniform(.3,4)/R); N.WA*=t; N.WI*=t; return N
for kind in ['all newborns vaccinated','h in one city','tiny h, one city','infected arrivals, one city','all arrivals infected','tiny h, R0 = 1']:
    bad=0; worst=0; gap=0; top=-9; mn=9; C=12
    for _ in range(C):
        N=make(kind); n=N.n; lo=N.eq('low'); hi=N.eq('high'); gap=max(gap,abs(lo-hi).max()); lam=N.spec(lo).real.max(); top=max(top,lam); mn=min(mn,lo[n:2*n].min())
        S=[np.r_[np.ones(n),np.zeros(3*n)],np.r_[np.zeros(3*n),np.ones(n)],np.r_[np.zeros(n),np.ones(n),np.zeros(2*n)],np.r_[np.zeros(2*n),np.ones(n),np.zeros(n)],rng.dirichlet([.3]*4,n).T.ravel()]
        for u0 in S:
            s=solve_ivp(N.F,(0,60/-lam+500),u0,method='BDF',jac=N.jac,rtol=1e-7,atol=1e-13); d=abs(s.y[:,-1]-lo).max(); worst=max(worst,d); bad+=d>1e-6
    print(f"{kind:30s} networks {C}, starts 5 each, not at the equilibrium: {bad}, worst distance {worst:.1e}, two iterations differ by {gap:.1e}, largest Re eigenvalue {top:.1e}, smallest a* {mn:.1e}",flush=True)

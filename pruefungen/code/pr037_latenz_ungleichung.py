# Aufruf: python3 -W ignore pr037_latenz_ungleichung.py SEED
# Suche nach negativem R: Zufall ueber 12 Groessenordnungen + lokale Minimierung von R/Abstand^2; Positivkontrollen
import numpy as np, sys
from scipy.optimize import minimize
from mpmath import mp, mpf, log as mlog
rng=np.random.default_rng(int(sys.argv[1]))
def h(d): # h(1+d) stabil
    return np.where(np.abs(d)<1e-4, d*d/2-d**3/3+d**4/4, d-np.log1p(d))
def R(st,q,ka=1.0,kh=1.0):
    X,A,Y,Z=st; x,a,y,z=q
    s,e,v,w=x/X,a/A,y/Y,z/Z
    return kh*h(e/v-1)+(1-x)*(h(w/s-1)+h(1/w-1))+x*h(1/s-1)-ka*A*(e/v-1)*(v/w-1)
def simp(N,ext):
    p=10**rng.uniform(-ext,0,(4,N)); return p/p.sum(0)
for ka,kh,name in ((1,1,"Satz"),(1,0,"Kontrolle ohne h(rho)"),(4,1,"Kontrolle 4-fache Kopplung")):
    neg=0;mn=np.inf;N=0
    for ext in (1,3,6,12):
        for _ in range(5):
            st=simp(400000,ext);q=simp(400000,ext);r=R(st,q,ka,kh);neg+=(r<0).sum();N+=r.size;mn=min(mn,r.min())
            # nahe am Gleichgewicht
            eps=10**rng.uniform(-3,-.3,400000);q=st*(1+eps*rng.uniform(-1,1,(4,400000)));q/=q.sum(0);d=((q/st-1)**2).sum(0)
            r=R(st,q,ka,kh)/d;neg+=(r<-1e-7).sum();N+=r.size
    # lokale Minimierung von R / Summe (Verhaeltnis-1)^2/(1+..)
    best=np.inf
    def f(p):
        p=np.clip(p,-30,30)
        a=np.exp(p[:4]-p[:4].max());a/=a.sum();b=np.exp(p[4:]-p[4:].max());b/=b.sum()
        d=(np.log(b/a)**2).sum()
        if d<1e-6: return 1e3
        return float(R(a,b,ka,kh)/d)
    for _ in range(40):
        r=minimize(f,rng.normal(0,3,8),method='Nelder-Mead',options=dict(maxiter=1500,xatol=1e-6,fatol=1e-12));best=min(best,r.fun)
    print(f"{name}: {N} Punkte, negativ {neg}, kleinstes R {mn:.3e}, Minimum R/log-Abstand^2 {best:.3e}")

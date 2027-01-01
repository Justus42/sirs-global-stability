"""Second method for a persistent large wave next to a stable equilibrium: scipy DOP853, log variables for the infectivity chain (a=1)."""
import numpy as np
from scipy.integrate import solve_ivp
from local import unstable
for k,T,R0 in ((20,50,3),(14,50,3),(22,100,3)):
    r=k/T
    def f(t,x):
        S=1-x[1:].sum(); g=R0*S; J=g*np.exp(x[0]); d=np.empty_like(x); d[0]=g-1; d[1]=J-r*x[1]; d[2:]=r*(x[1:-1]-x[2:]); return d
    x0=np.zeros(k+1); x0[0]=np.log(1e-6)
    s=solve_ivp(f,(0,100*T),x0,method='DOP853',rtol=1e-9,atol=1e-12,max_step=.5)
    i=s.t>96*T; y=s.y[0][i]; print(f'k={k} T={T} R0={R0}: equilibrium unstable={unstable(1,k,T,R0)}, ln F range at end: {y.min():.2f} .. {y.max():.2f}')

# period map and Newton with scipy DOP853, state (u=ln i, r), w=1, g=c, contact rate R c (1+eps cos)
import numpy as np, sys
from scipy.integrate import solve_ivp
def P(z,c,R,eps,T,n=1):
    om=2*np.pi/T
    def f(t,y):
        i=np.exp(y[0]); b=R*c*(1+eps*np.cos(om*t)); return [b*(1-i-y[1])-c, c*i-y[1]]
    return solve_ivp(f,(0,n*T),z,method="DOP853",rtol=1e-10,atol=1e-12).y[:,-1]
def newton(z,c,R,eps,T):
    for _ in range(30):
        b=P(z,c,R,eps,T); J=np.empty((2,2))
        for k in range(2):
            e=np.zeros(2); e[k]=1e-6; J[:,k]=(P(z+e,c,R,eps,T)-P(z-e,c,R,eps,T))/2e-6
        d=np.linalg.solve(np.eye(2)-J,b-z); z=z+d
        if abs(d).max()<1e-10: break
    return z,np.linalg.eigvals(J),abs(P(z,c,R,eps,T)-z).max()

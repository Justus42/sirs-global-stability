# Theorem 1 needs strong connection: city 1 infects city 2 but not vice versa; g=w=1 in both
import numpy as np
from scipy.integrate import solve_ivp
def f(t,y):
    i=y[:2];r=y[2:];C=1+.3*np.cos(2*np.pi*t); F=np.array([2*C*i[0],.5*C*i[0]+2*C*i[1]]); s=1-i-r
    return np.r_[F*s-i,i-r]
for i0 in ([.1,.1],[0,.1]): print("start",i0,"i after 200 periods",solve_ivp(f,(0,200),np.r_[i0,0,0],rtol=1e-10,atol=1e-13).y[:2,-1])

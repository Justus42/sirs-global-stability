# fixed-step RK4 period map, state (u=ln i, r)
import numpy as np, sys
from numba import njit, prange
@njit(cache=True)
def step(u,r,b1,b2,b3,c,h):
    def f(u,r,b):
        i=np.exp(u); return b*(1-i-r)-c, c*i-r
    a,d=f(u,r,b1); a2,d2=f(u+h/2*a,r+h/2*d,b2); a3,d3=f(u+h/2*a2,r+h/2*d2,b2); a4,d4=f(u+h*a3,r+h*d3,b3)
    return u+h/6*(a+2*a2+2*a3+a4), r+h/6*(d+2*d2+2*d3+d4)
@njit(cache=True)
def per(u,r,R,c,eps,T,n,N):
    h=T/N; om=2*np.pi/T
    for p in range(n):
        for k in range(N):
            t=k*h
            u,r=step(u,r,R*c*(1+eps*np.cos(om*t)),R*c*(1+eps*np.cos(om*(t+h/2))),R*c*(1+eps*np.cos(om*(t+h))),c,h)
    return u,r

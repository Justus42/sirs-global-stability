"""Model (1) of SATZ.md for n cities, written from the text, and its equilibrium."""
import numpy as np
from scipy.optimize import fsolve
class Net:
    def __init__(s,al,ka,ga,de,nu,mu,WA,WI,p=0.,ea=0.,ey=0.,h=0.):
        n=len(al); f=lambda v:np.broadcast_to(np.asarray(v,float),(n,)).copy()
        s.n=n; s.al,s.ka,s.ga,s.de,s.nu,s.mu,s.p,s.ea,s.ey,s.h=map(f,(al,ka,ga,de,nu,mu,p,ea,ey,h)); s.WA=np.array(WA,float); s.WI=np.array(WI,float)
        s.r=s.al+s.ka+s.mu; s.g=s.ga+s.mu
    def F(s,t,u):
        x,a,y,z=u.reshape(4,s.n); J=x*(s.h+s.WA@a+s.WI@y)
        return np.r_[s.mu*(1-s.p-s.ea-s.ey)-(s.mu+s.nu)*x+s.de*z-J, s.mu*s.ea+J-s.r*a, s.mu*s.ey+s.al*a-s.g*y, s.mu*s.p+s.ka*a+s.ga*y+s.nu*x-(s.de+s.mu)*z]
    def jac(s,t,u):
        n=s.n; x,a,y,z=u.reshape(4,n); f=s.h+s.WA@a+s.WI@y; D=np.diag; O=np.zeros((n,n)); xA=x[:,None]*s.WA; xI=x[:,None]*s.WI
        return np.block([[D(-(s.mu+s.nu)-f),-xA,-xI,D(s.de)],[D(f),xA-D(s.r),xI,O],[O,D(s.al),D(-s.g),O],[D(s.nu),D(s.ka),D(s.ga),D(-(s.de+s.mu))]])
    def R0(s):
        X=(s.de+s.mu*(1-s.p))/(s.de+s.mu+s.nu); return max(abs(np.linalg.eigvals(X[:,None]*(s.WA/s.r+s.WI*s.al/(s.r*s.g)))))
    def x_of_f(s,f):
        """equilibrium of each city for a constant force f; affine relations solved exactly"""
        a0=s.mu*s.ea/s.r; a1=1/s.r; y0=(s.mu*s.ey+s.al*a0)/s.g; y1=s.al*a1/s.g          # a=a0+a1 J, y=y0+y1 J, z=1-x-a-y
        x=(s.mu*(1-s.p-s.ea-s.ey)+s.de*(1-a0-y0))/(s.mu+s.nu+s.de+f*(1+s.de*(a1+y1))); J=x*f; return x,a0+a1*J,y0+y1*J
    def eq(s,start='low',it=200000,tol=1e-15):
        """monotone iteration from f=h (low) or from an upper bound (high)"""
        f=s.h+(0 if start=='low' else (s.WA+s.WI).sum(1))
        for _ in range(it):
            x,a,y=s.x_of_f(f); f1=s.h+s.WA@a+s.WI@y
            if (abs(f1-f)<=tol*(f1+1e-300)).all(): break
            f=f1
        x,a,y=s.x_of_f(f1); return np.r_[x,a,y,1-x-a-y]
    def spec(s,u):
        """eigenvalues on the invariant subspace x+a+y+z=1"""
        n=s.n; J=s.jac(0,u); I=np.eye(n); O=0*I; P=np.block([[I,O,O],[O,I,O],[O,O,I],[-I,-I,-I]]); return np.linalg.eigvals(J[:3*n]@P)

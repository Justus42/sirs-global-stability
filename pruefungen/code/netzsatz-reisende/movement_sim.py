"""Statement 5: simulation (numerics, no proof). SIRS in two stages (kappa = gamma, both stages infect alike, alpha = 1), so it is
the model of the theorem plus movement. A small contact rate between all cities makes the network irreducible."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from movement import equilibrium,Q
which=sys.argv[1]
y5=[Q(v,10**7) for v in [209,3573,7836,8373,1677]]; x,z,b=equilibrium(y5,Q(69,100000),Q(1415,10000)); n=5; d=.00069
M=float(sys.argv[2]); eps=1e-7; b=np.array([float(v) for v in b]); W=np.diag(b)+eps*(1-np.eye(n)); al=1.
mv=lambda v:M*(np.roll(v,1)-v)
def f(t,u):
    x,a,y,z=u.reshape(4,n); J=x*(W@(a+y)); return np.r_[-J+d*z+mv(x),J-(al+1)*a+mv(a),al*a-y+mv(y),a+y-d*z+mv(z)]
def jac(t,u):
    h=1e-7; F=f(t,u); return np.array([(f(t,u+h*e)-F)/h for e in np.eye(4*n)]).T
u0=np.array([float(v) for v in x+[v*0 for v in y5]*2+z]); Y=np.array([float(v) for v in y5]); u0[n:2*n]=Y/2; u0[2*n:3*n]=Y/2
from scipy.optimize import fsolve
g=lambda w:(lambda F,u:np.r_[F[:3*n],u.reshape(4,n).sum(0)-1])(f(0,w),w)
e=fsolve(g,u0,xtol=1e-14); res=abs(f(0,e)).max(); T=np.r_[np.eye(3*n),-np.tile(np.eye(n),(1,3))]; lam=np.linalg.eigvals(jac(0,e)[:3*n]@T); l=lam[lam.real.argmax()]
s=e.copy(); s[n:3*n]*=1.01; s[3*n:]-=(s.reshape(4,n).sum(0)-1)
if which=='long':
    so=solve_ivp(f,(0,40000),s,method='LSODA',rtol=1e-9,atol=1e-14,t_eval=np.linspace(0,40000,8001)); I=so.y[n:3*n].reshape(2,n,-1).sum(0)/(e[n:2*n]+e[2*n:3*n])[:,None]; i=3
    print(f"M={M}: residual {res:.0e}, leading eigenvalue {l:.6f}; infected in city 4 relative to equilibrium: first 10% {I[i,:800].min():.3f}..{I[i,:800].max():.3f}, last 10% {I[i,-800:].min():.3g}..{I[i,-800:].max():.3g}; size {so.y.reshape(4,n,-1).sum(0).min():.6f}")

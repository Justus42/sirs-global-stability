"""Cross-check of equations (4), (5) in BEWEIS.md for example B at the equilibrium: with u = exp(-z t) and z the root from
certify_roots.py, the value of a newly infected person computed from (4), (5) must be 1. Floating point only."""
import numpy as np
from scipy.integrate import solve_ivp, quad
z=complex(.0274612304616,.3007413443252);F=0.0669966194496;c=2/(1-np.exp(-10)/2);b=8.;S=.5
Gam=lambda x:(lambda s:s**3*(10-15*s+6*s*s))(x/8)
# p(t,x)=e^{-zt}q(x): along path d/ds e^{-zs}q = F[Gam p+(1-Gam)u] -> q' = z q + F(Gam q+1-Gam), q(b)=0
# p(t,x) = exp(-z t) q(x)
so=solve_ivp(lambda x,q:z*q+F*(Gam(x)*q+1-Gam(x)),(b,0),[0j],rtol=1e-11,atol=1e-13,dense_output=True)
q=lambda x:so.sol(x)[0]
# infected: q(-w)= e^{-zw} q(0) - F(1-e^{-zw})/z
q0=q(0.); fh=lambda s:np.exp(-10*s)/(1+s)
A=q0*fh(z)-F*(1-fh(z))/z
G=c*(1-fh(1+z))/(1+z)   # c E int_0^eta e^{-(1+z)s}
n=F/2; surv=lambda x:np.exp(-F*8*((x/8)**4*(2.5-3*x/8+(x/8)**2)))
I=lambda f:quad(lambda x:f(x).real,0,b,epsabs=1e-12)[0]+1j*quad(lambda x:f(x).imag,0,b,epsabs=1e-12)[0]
d=S-I(lambda x:Gam(x)*n*surv(x)*q(x))
print("value of a new infection at the root:", A + G * d, "(must be 1)")

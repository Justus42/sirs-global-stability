"""Quick numerical checks (hints, not proofs)."""
import numpy as np
from scipy.integrate import quad
rng=np.random.default_rng(1)
# A: pointwise inequality z^2-Lz+2L^2/pi^2 >= sum d_k sin((2k+1) pi z/L), extremal law
L=1.; z=np.linspace(0,8,80001); k=np.arange(1,4000)
s=np.zeros_like(z)
for j in k: s+=8/(np.pi**3*(2*j+1))*(1-1/(2*j+1)**2)*np.sin((2*j+1)*np.pi*z)
far=abs(z-np.round(z))>.01      # the series jumps at integers; partial sums overshoot there (Gibbs), the limit does not
d=z*z-z+2/np.pi**2-s
print('A: min of left minus right away from the jumps',d[far].min(),' max |diff| on (0.01,.99)',abs(d[far&(z<1)]).max())
f=lambda x:np.pi*(1-x)*np.sin(np.pi*x)
m=[quad(lambda x:x**i*f(x),0,1)[0] for i in range(3)]
w=np.linspace(.01,400,20000); xs,ws=np.polynomial.legendre.leggauss(600); xs=(xs+1)/2; ws=ws/2
print('A: extremal mass,mean,second',m,' CV',np.sqrt(m[2]/m[1]**2-1),' min E sin',((ws*f(xs))@np.sin(np.outer(xs,w))).min())
# C: Q(g(F))<=Q(F) for g increasing, g(x)/x decreasing; control g=x^1.5 must fail
Q=lambda x:np.log(x.mean())-np.log(x).mean()
gs={'x/(1+x)':lambda x:x/(1+x),'1-exp(-x)':lambda x:1-np.exp(-x),'x^0.4':lambda x:x**.4,'min(x,1)':lambda x:np.minimum(x,1),'log(1+x)':np.log1p}
worst=max((Q(g(F))-Q(F)) for _ in range(20000) for F in [np.exp(rng.normal(0,rng.uniform(.1,4),rng.integers(2,30)))] for g in gs.values())
ctrl=max(Q(F**1.5)-Q(F) for _ in range(200) for F in [np.exp(rng.normal(0,1,10))])
print('C: max Q(g(F))-Q(F) =',worst,' control x^1.5:',ctrl)

"""Better example for Theorem 3: R0 = 3, 16 stages, mean 52 (same exact counter as exact_count.py)."""
import exact_count as e
from flint import fmpq
e.K=16; e.TAU=fmpq(13,4); e.R0=fmpq(3)
Q=fmpq
z=e.fmpq_poly([0,1])
def h(p):
    F=e.R0*(1-1/e.R0-p/e.R0*52)/53; q=e.fmpq_poly([1,Q(13,4)])**16; o=e.fmpq_poly([1])
    return F/e.R0, z*z*q+p*z*(q-o)+F*(z*q+q-o)
for p in (Q(0),Q(1,43),Q(1,28)):
    i,f=h(p); f=e.fmpq_poly([f[k] for k in range(1,f.degree()+1)]); print("R0=3, 16 stages, mean 52, p",p,"i*",i,"roots Re>0",e.rhp(f))

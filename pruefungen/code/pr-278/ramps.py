"""Follow-up check at d3b09fe: ramps example (b constant), shorter infections, and the limit -B/(2A).  Floating point."""
from core import *
D=np.r_[np.full(10,.05),np.full(200,.01),np.full(27,2.5),np.full(50,.1)]; e=np.r_[0,np.cumsum(D)]; a=(e[1:]+e[:-1])/2
H=np.interp(a,[0,.5,1.5,2.5,70,75],[1,1,20,1,1,0]); l,w=.2,.1
# limit model: s0'=-l s+w(1-s)
s=w/(l+w)+(1-w/(l+w))*np.exp(-(l+w)*a); N=(H*s*D).sum(); 
print('limit -B/2A', -(1+w*(H*D).sum())/(2*(H*s*D).sum()), 'sum',D.sum())
for days in (7,5,4,3.5,3,2,1,.5,.25,.1):
    g=365/days; Om=np.sqrt(l*g); A=(D,l,g,w,H); best=None
    for f in (.85,.95,1,1.05,1.15):
        z=newton(1j*Om*f,*A)
        if z is not None and abs(z.imag)>.5*Om and (best is None or z.real>best.real): best=z
    print(days,Om,best, count(*A,n=250) if days in (4,3.5,3,1) else '')

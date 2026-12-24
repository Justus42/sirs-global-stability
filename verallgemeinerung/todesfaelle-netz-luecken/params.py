"""Random rates (floating point): Lemma 1 gives admissible rates, the simple sufficient condition, how often condition (F) holds."""
import numpy as np
rng=np.random.default_rng(5); K=400000
mu,nu,ka,al,ga,de,da,dy,eta=np.exp(rng.normal(0,2.5,(9,K)))
def roots(nu,ka,al,ga,de,da,dy,eta):
    rh,ro,eh=al+ka+da,ga+dy,de+eta; b=eh+nu; f1=2*eta*nu/(b+np.sqrt(b*b-4*eta*nu)); f2=b-f1
    N=lambda q:(eh-q)*(rh-q)*(ro-q)-de*(ka*(ro-q)+al*ga)      # N(-q); l1 is its smallest zero, 0<l1<ro
    return rh,ro,eh,f1,f2,N
rh,ro,eh,f1,f2,N=roots(nu,ka,al,ga,de,da,dy,eta); M=(f1<ro)&(N(f1)>=0)
d1=eh-f1; k1=ka*de/d1; a1=rh-f1-k1; g1=de*al*ga/(d1*a1); y1=ro-f1-g1
print('condition (M) holds for %.3f of the draws; there all new rates are >= 0:'%M.mean(),bool((np.minimum.reduce([nu-f1,d1,k1,a1,g1,y1/ro+1e-9])[M]>=0).all()))
print('control: outside (M) a new rate is negative in %.3f of the draws'%(np.minimum.reduce([a1,g1,y1])[~M]<0).mean())
da2,dy2=da+eta,dy+eta; r=roots(nu,ka,al,ga,de,da2,dy2,eta); print('eta <= d_a, d_y implies (M):',bool(((r[3]<r[1])&(r[5](r[3])>=0)).all()))
def small(lo,hi,N):
    for _ in range(200): mid=(lo+hi)/2; s=N(mid)>0; lo=np.where(s,mid,lo); hi=np.where(s,hi,mid)
    return lo
for name,e in (('eta = 0',0*eta),('eta <= d_a, d_y',eta)):
    dA,dY=da+e,dy+e; rh,ro,eh,f1,f2,N=roots(nu,ka,al,ga,de,dA,dY,e)
    I1=ka*(rh-ro)<=al*ga; I2=ka*(eh-ro)<=al*ga; L1=small(0*ro,ro,N); L2=small(ro,rh,lambda q:-N(q)); L3=eh+rh+ro-L1-L2
    V=(f2-L2)*(rh-L1)*(ro-L1)>=(eh-L2)*(L2-L1)*(L3-L1); c=~I1&~I2
    print(f'{name}: (I1) or (I2) {(I1|I2).mean():.3f}, neither {c.mean():.3f}, of these (F) holds in {V[c].mean():.3f}; control: (F) whenever (I2) and not (I1): {bool(V[~I1&I2].all())}')
# the example of the earlier text: al=10 ka=2 ga=1 de=8 d_a=0 d_y=3/2
N=np.poly([-8,-12,-2.5]);N[2]-=16;N[3]-=8*(2*2.5+10);l=np.sort(-np.roots(N).real);print('example: l =',l.round(4),' (F) holds for nu >= %.3f'%((8-l[1])*((l[1]-l[0])*(l[2]-l[0])/((12-l[0])*(2.5-l[0]))-1)))

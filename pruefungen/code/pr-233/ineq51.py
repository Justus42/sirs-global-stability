"""Search for a counterexample to Theorem 5.1 (m E[F/y] <= E[F], N>m, E[(y-m)/(N-m)]>=0) on periodic courses, by minimisation.
r=y'/y+gamma>0 is the free course, then F=r y/x>0. E F - m E[F/y] = Cov(F/y,y) and E[(y-m)/(N-m)] = Cov(y,1/(N-m)), so the scale-free values minimised are the two correlations.
Kernels, all log-convex: steps (piecewise constant falling hazard), heavy (vertical drop, tail t^(-3/2)), sum of both; jump at 0.  Control: sure protection for a time, then constant hazard (theorem must fail)."""
import sys,numpy as np
np.seterr(all='ignore')
from scipy.optimize import minimize
from scipy.special import erfcx
kind,what,seed,cnt=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); rng=np.random.default_rng(seed); n=512; k=np.fft.rfftfreq(n,1/n); K=5
gx,gw=np.polynomial.legendre.leggauss(24)
def kernel(kind=kind):
    """returns function iw -> P^(iw)"""
    if kind=='sum':    # a sum of log-convex curves is log-convex: not completely monotone, vertical drop, heavy tail, jump
        f1,f2,w=kernel('steps'),kernel('heavy'),rng.uniform(.1,.9); return lambda z:w*f1(z)+(1-w)*f2(z)
    c=1. if rng.random()<.4 else rng.uniform(.05,1)
    if kind=='steps':
        J=int(rng.integers(1,6)); hz=np.sort(np.exp(rng.uniform(-7,3,J)))[::-1]; br=np.r_[0,np.cumsum(rng.exponential(size=J-1)/hz[:-1])]
    elif kind=='control':
        J=2; hz=np.array([0,np.exp(rng.uniform(-3,3))]); br=np.array([0,1.]); c=1
    if kind in('steps','control'):
        def f(z):
            out=0; p=c
            for j in range(J):
                e=p*np.exp(-z*br[j]); s=z+hz[j]
                if j<J-1: D=br[j+1]-br[j]; out=out+e*D*np.where(abs(s*D)<1e-9,1,(1-np.exp(-s*D))/np.where(s==0,1,s*D)); p*=np.exp(-hz[j]*D)
                else: out=out+e/s
            return out
        return f
    if kind=='heavy':   # 1/P^=(l+(p+q)sqrt l+pq)/c : vertical drop, tail t^(-3/2)
        p,q=np.exp(rng.uniform(-2.5,2,2)); return lambda z:c/((np.sqrt(z)+p)*(np.sqrt(z)+q))
def parts(th,Pf,cache):
    L=np.exp(np.clip(th[0],-3,6)); g=np.exp(np.clip(th[1],-6,9)); A=1/(1+np.exp(-th[2])); a=th[3:3+K]; b=th[3+K:]
    t=np.arange(n)/n; j=np.arange(1,K+1)[:,None]; lr=(a[:,None]*np.cos(2*np.pi*j*t)+b[:,None]*np.sin(2*np.pi*j*t)).sum(0)
    r=np.exp(np.clip(lr,-25,25)); r*=g/r.mean(); ik=2j*np.pi*k/L; R=np.fft.rfft(r-g); R[0]=0; ik1=ik.copy(); ik1[0]=1
    ly=np.fft.irfft(R/ik1,n); y=np.exp(ly-ly.max())
    key=round(L,12)
    if key not in cache:
        if len(cache)>4: cache.clear()
        z=ik.copy(); z[0]=1e-300 if kind in('heavy','sum') else 0; cache[key]=Pf(z)
    Z=g*np.fft.irfft(np.fft.rfft(y)*cache[key],n); s=A/(y+Z).max(); y=y*s; Z=Z*s; x=1-y-Z; F=r*y/x; m=y.mean()
    return y,Z,x,F,m,g
def val(th,Pf,cache):
    """10 = course rejected: not resolved on the grid, or range of y above e^12 (rounding)"""
    y,Z,x,F,m,g=parts(th,Pf,cache); v=((y/m-1)**2).mean()
    if not np.isfinite(v) or v<1e-6 or y.min()<np.exp(-12)*y.max() or F.max()>1e6*F.mean(): return 10.
    if max(np.abs(np.fft.rfft(q)[-n//8:]).max()/np.abs(np.fft.rfft(q)).max() for q in (y,F,F/y))>1e-10: return 10.
    q=F/y if what=='main' else 1/(1-Z-m); return np.corrcoef(q,y)[0,1] if q.std()>1e-9*abs(q).mean() and (what=='main' or (1-Z).min()>m) else 10.
best=np.inf; worst=np.inf; neg=0; runs=0; skip=0
for _ in range(cnt):
    Pf=kernel(); cache={}
    f=lambda th:val(th,Pf,cache)
    cand=[np.r_[rng.uniform(-3,5),rng.uniform(-3,7),rng.uniform(-3,6),rng.normal(size=2*K)*rng.choice([.1,1,4])/np.tile(np.arange(1,K+1),2)] for _ in range(12)]
    vs=[f(c) for c in cand]; th=cand[int(np.argmin(vs))]
    res=minimize(f,th,method='Nelder-Mead',options=dict(maxfev=1500,xatol=1e-4,fatol=1e-10)); thb=res.x
    if res.fun>=9: skip+=1; continue
    runs+=res.nfev+len(cand); best=min(best,res.fun); neg+=res.fun<-1e-7
    y,Z,x,F,m,g=parts(thb,Pf,cache); worst=min(worst,(1-Z).min()/m)
print(f'{kind}, {what}, seed {seed}: {cnt} kernels, {runs} courses: smallest correlation {best:.2e}, kernels with a negative value {neg}, smallest min N/m at the optimum {worst:.6f}, skipped {skip}')

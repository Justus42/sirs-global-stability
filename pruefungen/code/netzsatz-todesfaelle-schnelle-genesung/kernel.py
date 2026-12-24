"""Lemma 2 (kernel of [K]) on its own: random + local minimisation, and its use range. Control: q=1, M<s."""
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1])); 
def K(be,xi,s,M,q=None):
    q=np.maximum(1,be) if q is None else q; d=1+be; chi=np.where(xi>=1,xi**-.5,1-.5*np.log(xi)); B=s-M+be*xi; W=d/M-1
    return np.log(s)+xi/s-xi+(1-chi**2)/q*B+W*(B/q-(xi-1))
n=4000000; w=rng.choice([.3,2,8],n)
be=np.exp(w*rng.normal(0,1,n)); xi=np.exp(np.clip(w*rng.normal(0,1,n),-30,15)); s=np.exp(np.clip(w*rng.normal(0,1,n),-20,15)); M=s*np.exp(w*abs(rng.normal(0,1,n)))
sz=lambda be,xi,s,M:1+abs(np.log(s))+xi/s+xi+(1+be)/M*(s+be*xi+xi)+M+be*xi+s
v=K(be,xi,s,M)/sz(be,xi,s,M); print('random',n,'negative',(v<-1e-12).sum(),'min %.1e'%v.min())
v=K(be,xi,s,M,1.)/sz(be,xi,s,M); print('control q=1: negative',(v<-1e-9).sum())
M2=s*np.exp(-w*abs(rng.normal(0,1,n))*.3); v=K(be,xi,s,M2)/sz(be,xi,s,M2); print('control M<s: negative',(v<-1e-9).sum())
def f(p):
    be,xi,s=np.exp(np.clip(p[:3],-40,40)); M=s*(1+p[3]**2); dist=np.log(s)**2+np.log(xi)**2+(np.log(M/(1+be)))**2
    return K(be,xi,s,M)/min(1,dist+1e-300) if dist>1e-8 else 1.
best=min((minimize(f,rng.normal(0,rng.choice([.5,2,5]),4),method='Nelder-Mead',options=dict(maxiter=1500,xatol=1e-9,fatol=1e-13)) for _ in range(300)),key=lambda r:r.fun)
print('smallest K/min(1,dist^2) %.3e'%best.fun,'at log(beta,xi,s)',best.x[:3],'M/s',1+best.x[3]**2)

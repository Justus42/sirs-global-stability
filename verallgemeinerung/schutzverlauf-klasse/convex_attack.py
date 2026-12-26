"""Convex protection curves (mixtures of tents): is <J ln S> <= <J><ln S> (mode ss)? Is (*) (mode star)? Exact for pulses on a grid, optimised with L-BFGS.
Prints (n, K, mode), smallest value divided by ln<S>-<ln S>."""
import jax, jax.numpy as jnp, numpy as np, sys
jax.config.update('jax_enable_x64',True)
from scipy.optimize import minimize
from multiprocessing import Pool
def lnmean(a,b):
    d=b-a; sm=jnp.abs(d)<1e-4*(a+b); dd=jnp.where(sm,1.,d); m=(a+b)/2
    return jnp.where(sm,jnp.log(m)-d*d/(24*m*m),(b*jnp.log(b)-a*jnp.log(a))/dd-1)
def make(n,K,mode):
    k=np.arange(K+1); tl=np.arange(1,K+1); Tn=np.maximum(1-k[:,None]/tl[None],0); idx=(np.arange(n)[:,None]-k)%n
    def f(v):
        w=jax.nn.softmax(v[n:n+K]); p=Tn@w
        x=jax.nn.softmax(v[:n]); Z=x[idx]@p; M=x/Z.max()*(1-jnp.exp(-jnp.exp(jnp.clip(v[-1],-8,2.5)))); 
        Sp=1-M[idx]@p; Sm=Sp+M; Sn=jnp.roll(Sm,-1); m=lnmean(Sp,Sn).mean(); 
        ms=((Sp+Sn)/2).mean(); q=jnp.log(ms)-m+1e-10
        if mode=='ss': return (m-(M*lnmean(Sp,Sm)).sum()/M.sum())/q
        return (m+jnp.log(jnp.log(Sm/Sp).sum())-jnp.log(M.sum()))/q
    return jax.jit(jax.value_and_grad(f)),f
def job(a):
    n,K,mode=a; g,_=make(n,K,mode); best=(9,)
    rng=np.random.default_rng(n+K)
    def fn(x):
        v,gr=g(x); return (float(v),np.array(gr)) if np.isfinite(v) else (1e3,0*x)
    for t in range(8):
        x=np.r_[rng.normal(size=n)*rng.choice([.5,3]),rng.normal(size=K)*rng.choice([.5,3]),rng.uniform(-3,2)]
        r=minimize(fn,x,jac=True,method='L-BFGS-B',options=dict(maxiter=400))
        if r.fun<best[0]: best=(r.fun,r.x)
    e=lambda x:np.exp(x-x.max())/np.exp(x-x.max()).sum()
    return a,best[0],e(best[1][:n]),e(best[1][n:n+K]),best[1][-1]
if __name__=='__main__':
    np.set_printoptions(precision=3,suppress=True)
    with Pool(4) as p:
        for r in p.imap(job,[(8,4,'ss'),(8,8,'ss'),(12,7,'ss'),(16,24,'ss'),(8,4,'star'),(12,7,'star'),(12,24,'star'),(16,8,'star')]): print(r[0],'%.4g'%r[1],flush=True)

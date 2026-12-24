"""Same as city.py, but ln r is a trigonometric polynomial with M modes on N >> M points; every hit is re-evaluated on 4N points."""
import numpy as np
from scipy.optimize import minimize
from city import *

def basis(M, N):
    th = np.arange(N)/N
    return np.stack([f(2*np.pi*k*th) for k in range(1, M+1) for f in (np.cos, np.sin)], 1)

def full(c, B): return np.concatenate([B@c[:-3], c[-3:]])

def evaluate(kind, c, N):
    """gap and unevenness on N points"""
    M = (len(c)-3)//2; C = City(kind, N); X = full(c, basis(M, N))
    return C.gap(X, False), uneven(C, X)[0]

def ratio_search(kind, M, N, rng, starts, maxiter=400, Lrange=(0.3, 100), krange=(1e-3, 1e2), init=None, eps=1e-9, bmax=8., Q0=0.0):
    C = City(kind, N); B = basis(M, N); out = []
    kk = np.repeat(np.arange(1, M+1), 2)
    def g(c):
        X = full(c, B); J, G = C.gap(X)
        if J >= 1e3: return J, np.zeros_like(c)
        Q, GQ = uneven(C, X)
        f = J/(Q+eps); G = G/(Q+eps)-J*GQ/(Q+eps)**2
        if Q0 > 0 and Q < Q0:                       # keep the course away from the constant one
            u = np.log(Q0/(Q+1e-12)); f += u*u; G = G-2*u*GQ/(Q+1e-12)
        return f, np.concatenate([B.T@G[:N], G[N:]])
    for i in range(starts):
        for _ in range(500):
            if init is not None: c = init[i % len(init)]*(1+.05*rng.normal(size=2*M+3)*(i >= len(init)))
            else:
                L = np.exp(rng.uniform(*np.log(Lrange)))
                c = np.concatenate([rng.normal(size=2*M)*rng.choice([.1, .5, 2])/kk**rng.choice([1, 2])*min(1, 6/L), [rng.normal()*.5, rng.uniform(*np.log(krange)), np.log(L)]])
            if C.gap(full(c, B), False) < 1e2: break
        else: continue
        bd = [(-bmax/k, bmax/k) for k in kk]+[(-8, 8), tuple(np.log(krange)), tuple(np.log(Lrange))]
        res = minimize(g, c, jac=True, method='L-BFGS-B', bounds=bd, options=dict(maxiter=maxiter, maxfun=2*maxiter, maxcor=20))
        J, Q = evaluate(kind, res.x, 4*N)
        out.append((J/(Q+eps) if J < 1e3 else np.inf, res.fun, J, Q, np.exp(res.x[-2]), np.exp(res.x[-1]), res.x))
    out.sort(key=lambda t: t[0]); return out

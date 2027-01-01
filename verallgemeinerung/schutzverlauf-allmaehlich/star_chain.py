"""Search for violations of (*) <ln S> >= ln(<J>/<F>) for chains of stages 
(rates r_k, susceptibilities s_k, first 0, last 1), for any
periodic F > 0 (10 steps, free heights and lengths). n' = A(F) n is linear, so the periodic state is an eigenvector.
value = <ln S> - ln rho, divided by ln<S> - <ln S>. Negative = violation. Floating point."""
import numpy as np, sys, warnings
warnings.filterwarnings('ignore')
from scipy.linalg import expm
from scipy.optimize import minimize


def value(th, r, s, sub=6):
    if not np.isfinite(th).all(): return 1e3
    k = len(th)//2; F = np.exp(np.clip(th[:k], -9, 7)); dt = np.exp(np.clip(th[k:], -9, 2.5)); m = len(s)
    B = np.diag(-r)+np.diag(r[:-1], -1); R = -np.diag(s); R[0] += s
    A = B+F[:, None, None]*R
    # graded substeps inside each step: nodes u^2
    u = np.linspace(0, 1, sub+1)**2; E = expm(A[:, None]*(dt[:, None]*np.diff(u))[..., None, None])
    if not np.isfinite(E).all(): return 1e3
    P = np.eye(m)
    for i in range(k):
        for j in range(sub): P = E[i, j]@P
    w, V = np.linalg.eig(P); n = np.real(V[:, np.argmax(w.real)]); n = np.abs(n/n.sum())
    T = dt.sum(); lnS = mS = J = 0.
    for i in range(k):
        for j in range(sub):
            n1 = E[i, j]@n; h = dt[i]*(u[j+1]-u[j]); a, b = s@n, s@n1; mid = s@(expm(A[i]*h/2)@n) if sub > 20 else None
            if mid is None:
                d0, d1 = s@A[i]@n, s@A[i]@n1
                lnS += h*(np.log(a)+np.log(b))/2+h*h/12*(d0/a-d1/b); x = h*(a+b)/2+h*h/12*(d0-d1)
            else: lnS += h*(np.log(a)+4*np.log(mid)+np.log(b))/6; x = h*(a+4*mid+b)/6
            mS += x; J += F[i]*x; n = n1
    lnS /= T; mS /= T; rho = J/(F@dt); v = np.log(mS)-lnS
    out = (lnS-np.log(rho))/(v+1e-7)+.1*max(0, 1e-3/(v+1e-12)-1)*(sub < 20)   # keep away from constant F
    return out if np.isfinite(out) else 1e3


def search(r, s, starts=3, k=10, seed=0, it=40):
    rng = np.random.default_rng(seed); best = (np.inf, None)
    for _ in range(starts):
        # start: one smooth bump per period, period around the natural delay
        per = rng.uniform(.4, 1.6)*np.sum(1/r[:-1]); x = np.cos(2*np.pi*(np.arange(k)+.5)/k)
        th = np.concatenate([rng.uniform(-1, 2)-np.log(np.sum(1/r[:-1]))+rng.uniform(.5, 3)*x, np.full(k, np.log(per/k))])
        o = minimize(value, th, args=(r, s), method='L-BFGS-B', options=dict(maxiter=it, maxfun=it*40))
        if o.fun < best[0]: best = (o.fun, o.x)
    return value(best[1], r, s, 24)


def units(K, c):  # protection in K equal units, each lost at rate 1 (K large: everybody 1-exp(-a)), after a safe phase Exp(c)
    return np.array([c, *np.arange(K, 0, -1.), 0.]), np.array([0, *(1-np.arange(K, 0, -1)/K), 1.])


if __name__ == '__main__':
    which = sys.argv[1]; rng = np.random.default_rng(5)
    if which == 'control':
        for c in (1., 3.): print('CONTROL two full stages then half rate', c, search(np.array([c, 1, 1, 0]), np.array([0, 0, 0, 1.]), 3), flush=True)
    if which == 'partial':
        for _ in range(7):
            c, s = 10**rng.uniform(-1, 1.5), rng.uniform(.03, .9); print(f'one partial stage c={c:.2f} s={s:.2f}', search(np.array([c, 1, 0]), np.array([0, s, 1.]), 2), flush=True)
    if which == 'units':
        for K, c in ((4, 1.), (4, 5.), (8, 1.)): print(f'{K} units, c={c}', search(*units(K, c), 2), flush=True)

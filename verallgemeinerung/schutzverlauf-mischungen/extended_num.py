"""Floating point checks for ERWEITERUNG.md (hints, not proofs). Notation as in check.py.

A  identity (2) at random points
B  smallest value of 𝓡 found by random search plus refinement among mixtures of 3 classes with (Lambda-1)(R0-1) <= 9, scaled;
   controls: 9 replaced by 25, and kappa = 1
C  random periodic J: <ln(S/rho)> = <𝓡>
"""
import numpy as np

def mixture(rng):
    n = rng.integers(1, 5); w = np.maximum(rng.dirichlet(np.full(n, .6)), 1e-9); w /= w.sum()
    ig = np.exp(rng.uniform(-3, 7, n))              # 1/gamma
    if rng.random() < .3: ig[0] = 0.                # share without protection
    return w, ig
def states(w, ig, beta, n, rng):
    u = np.exp(rng.normal(0, 1, (n, len(w)))*rng.choice([.3, 1.5], (n, 1))); v = np.exp(rng.normal(0, 1.5, n))
    if (ig == 0).any(): u[:, ig == 0] = v[:, None]
    ok = 1 + beta*((1 - v) + ((1 - u)*ig) @ w) > 1e-9
    return u[ok], v[ok]
rng = np.random.default_rng(5)
W = 3/20
def H(u, kap): return (kap - W)*(u - 1) + W*(1 - 1/u)
def sides(w, ig, beta, u, v, kap=None):
    """𝓡 by definition and by (2); beta may be an array"""
    kap = 3/(3 + beta) if kap is None else kap; k = np.reshape(kap, (-1, 1)); V = v[:, None]
    ub = (w*u).sum(-1); G = (w*ig*(u - 1)).sum(-1); s = 1 + beta*(1 - v - G)
    N = beta*(w*H(u, k)*(V - u)).sum(-1) + beta*(w*ig*(u - 1)*(V - u)).sum(-1) - beta*G*(v - ub)
    with np.errstate(all='ignore'):
        L = np.log(s) - ub*(1 - 1/s) - N
        R = (np.log(s) - ub*(s - 1)/s + beta*G*(1 - ub) + beta*(w*ig*(u - 1)**2).sum(-1)
             + beta*(w*H(u, k)*(u - V)).sum(-1))
    return L, R, s, N
worst = 0
for _ in range(400):
    w, ig = mixture(rng=rng); T = w @ (1 + ig); beta = np.exp(rng.uniform(-4, 2.2))/T; u, v = states(w, ig, beta, 300, rng)
    if len(v): L, R, s, N = sides(w, ig, beta, u, v); worst = max(worst, np.max(abs(L - R)/(1 + abs(R) + abs(N) + 1/s)))
print('A identity (2), largest relative error: %.1e' % worst)

def search(K, kap=None, Xmax=9, n=200000, rounds=25, keep=400):
    """coordinates: X, 3 log weights, 3 logit((1/g)/limit), log v, 3 log u"""
    lo = np.array([.02, -9, -9, -9, -9, -9, -9, -9, -4, -4, -4.]); hi = np.array([Xmax, 0, 0, 0, 6, 6, 6, 2, 2, 2, 2.])
    def f(z):
        X = z[:, 0]; w = np.exp(z[:, 1:4]); w /= w.sum(1)[:, None]; r = 1/(1 + np.exp(-z[:, 4:7])); v = np.exp(z[:, 7]); u = np.exp(z[:, 8:11])
        # 1/g = M r with M so large that the longest class is exactly at the bound: 1+M max r = Lam T, T = 1+M m
        lam = 1 + K/X; m = (w*r).sum(1); q = r.max(1) - lam*m
        M = np.where(q > 0, (lam - 1)/np.where(q > 0, q, 1), 1e4); M = np.minimum(M, 1e4)*np.minimum(1, np.exp(z[:, 4:7].min(1)))
        ig = r*M[:, None]; T = 1 + (w*ig).sum(1); beta = X/T; ok = 1 + ig.max(1) <= lam*T*(1 + 1e-9)
        L, R, s, N = sides(w, ig, beta, u, v, kap)
        d = (s - 1)**2 + beta*(w*(1 + ig)*(u - 1)**2).sum(1)
        R = np.where(ok & (s > 1e-9) & (d > 1e-8), R*(1 + d)/np.maximum(d, 1e-8), 9.); return np.where(np.isnan(R), 9., R)
    z = lo + (hi - lo)*rng.random((n, 11)); val = f(z); i = np.argsort(val)[:keep]; z, val = z[i], val[i]; h = (hi - lo)*.2
    for _ in range(rounds):
        y = np.clip(z[:, None] + h*rng.normal(size=(keep, 150, 11))*(rng.random((keep, 150, 11)) < .4), lo, hi).reshape(-1, 11)
        Z = np.r_[z, y]; V = np.r_[val, f(y)]; i = np.argsort(V)[:keep]; z, val = Z[i], V[i]; h = h*.8
    return val[0], z[0, 0] + 1
for K, kap, nm in ((9, None, ''), (25, None, 'control 25: '), (9, 1., 'control kappa = 1: ')):
    r = min(search(K, kap) for _ in range(3)); print('B %ssmallest scaled 𝓡 %.4f at R0 = %.2f' % ((nm,) + r))

n = 2048; err = 0; low = np.inf; used = 0
for _ in range(2000):
    w, ig = mixture(rng=rng); T = w @ (1 + ig)
    L = np.exp(rng.uniform(-1, 5)); z = 2j*np.pi*np.fft.rfftfreq(n, 1/n)/L; z[-1] = 0
    t = np.arange(n)/n; e = sum(rng.normal()/j*np.cos(2*np.pi*(j*t + rng.random())) for j in range(1, 7))
    J = np.exp(rng.uniform(.1, 2.5)*e); Jh = np.fft.rfft(J); y = np.fft.irfft(Jh/(1 + z), n)
    ug = np.stack([np.fft.irfft(Jh/(1 + z)/(1 + z*i), n) for i in ig], 1); Z = y + (ug*ig) @ w; sc = rng.uniform(.3, .999)/Z.max()
    J, y, ug, Z = J*sc, y*sc, ug*sc, Z*sc
    if min(y.min(), ug.min()) <= 0: continue
    S = 1 - Z; rho = J.mean()/(J/S).mean(); ys = (1 - rho)/T; X = 1/rho - 1
    _, R, s, _ = sides(w, ig, ys/rho, ug/ys, y/ys); m = np.log(S/rho).mean(); err = max(err, abs(m - R.mean())/(1e-3 + np.abs(R).mean()))
    if X <= 9 and ((1 + ig).max()/T - 1)*X <= 9: used += 1; low = min(low, R.min())
print('C periodic J: largest relative error of <ln s> = <𝓡>: %.1e; conditions hold in %d cases, smallest 𝓡 there %.1e' % (err, used, low))

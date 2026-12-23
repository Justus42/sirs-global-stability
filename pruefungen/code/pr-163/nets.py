"""Attack on Theorem 2: random networks (2-5 cities, different gamma, p, curves) with (B), (B_v) just satisfied in every city."""
import numpy as np
import time
from multiprocessing import Pool
from common import *
from theorem1 import rnd, scaled, grid1
def scale_v(d, p, target):
    """longest stretch of d with min Re V = target (p per own time unit)"""
    g = lambda c: (1 + p * curve_hat(1j * np.linspace(1e-3, 1, 1500) * 1.05 * p, [(w, c * m, k) for w, m, k in d]).real).min() - target
    lo, hi = 1e-3 / p, 1e3 / p
    if g(hi) > 0: return None
    for _ in range(35):
        c = (lo * hi) ** .5; lo, hi = (c, hi) if g(c) > 0 else (lo, c)
    return [(w, lo * m, k) for w, m, k in d]
def count(W, g, p, P, Pv):
    """i' = s W i - g i; city k: protection hat g_k P^, V = 1 + p_k Pv^"""
    n = len(g); T = np.array([mean(d) for d in P]); Tv = np.array([mean(d) for d in Pv])
    x = np.full(n, .5)                                              # force of infection at equilibrium, monotone iteration
    x = W @ np.full(n, 1.0) / (g * (1 + p * Tv))
    fx = lambda x: W @ (x / (g * (1 + p * Tv) + x * (1 + g * T)))
    for it in range(3000):
        xn = fx(x); done = abs(xn - x).max() < 1e-13 * xn.max(); x = xn
        if done: break
    if not done or x.min() < 1e-6: return None
    s = 1 / ((1 + p * Tv) + x * (1 + g * T) / g)
    def h(z):
        A = np.zeros((len(z), n, n), complex) - (s[:, None] * W)[None]
        for k in range(n): A[:, k, k] += z + g[k] + x[k] * (1 + g[k] * curve_hat(z, P[k])) / (1 + p[k] * curve_hat(z, Pv[k]))
        return np.linalg.det(A / (1 + z)[:, None, None])
    hi = max([m for d in P + Pv for _, m, _ in d]); C = 4 * (2 * p.max() + x.max() * 5 + g.max() * 5) + 4
    N = int(C * hi * 1.5) + 1500
    if N > 40000: return None
    w = np.unique(np.r_[np.geomspace(1e-7 / hi, C, 1000), np.linspace(C / N, C, N), np.geomspace(C, 1e3 * C, 400)])
    k = -(turns(h, w, .5) - np.angle(h(1j * w[-1:]))[0]) / np.pi
    return int(round(k)) if abs(k - round(k)) < 1e-2 else None
def job(seed):
    r = np.random.default_rng([11, seed]); out = np.zeros(4, int)
    t0 = time.time()
    while time.time() - t0 < 45:
        n = r.integers(2, 6); g = 10 ** r.uniform(-.5, .5, n); p = 10 ** r.uniform(-1, .5, n)
        P = [scaled(rnd(r, 1.), 10 ** r.uniform(-3, -1)) for _ in range(n)]; Pv = [scale_v(rnd(r, 1.), a, 10 ** r.uniform(-3, -1)) for a in p]
        if None in P or None in Pv: continue
        P = [[(w, m / a, k) for w, m, k in d] for d, a in zip(P, g)]
        W = 10 ** r.uniform(-3, 1, (n, n)) * g[:, None] * (r.random((n, n)) < .7) + np.roll(np.diag(10 ** r.uniform(-1, 1, n)), 1, 0)
        R = 1 + 10 ** r.uniform(-1.3, 1)
        for q, a in ((1, 0), (12, 2)):                              # control: natural curves stretched by 12
            Pq = [[(w, q * m, k) for w, m, k in d] for d in P]
            Wq = W * R / abs(np.linalg.eigvals(W / (g * (1 + p * np.array([mean(d) for d in Pv])))[:, None])).max()
            c = count(Wq, g, p, Pq, Pv)
            if c is not None: out[a] += 1; out[a + 1] += c > 0
    return out
if __name__ == "__main__":
    with Pool(2) as P: s = np.sum(P.map(job, range(2), 1), 0)
    print("networks: (B),(B_v) just hold:", s[0], "cases, unstable", s[1], "| control, natural durations x12:", s[2], "cases, unstable", s[3])

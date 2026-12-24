"""Attack on Theorem 1 and on the converse claim in section 2, with general distributions (mixtures of fixed, gamma, exponential)
scaled so that (B) only just holds.  Hint, not evidence: the theorem is proved by hand."""
import numpy as np, sys
from multiprocessing import Pool
from common import *
def rnd(r, scale):
    n = r.integers(1, 4); w = r.dirichlet(np.ones(n)); ks = r.choice([INF, INF, 1.0, 2.5, 5., 20., 100.], n)
    return [(a, b, k) for a, b, k in zip(w, scale * 10 ** r.uniform(-1, 0, n), ks)]
def grid1(d):                       # Re D <= 0 needs w <= 1, because |Re curve_hat(iw)| <= 1/w
    hi = max(m for _, m, _ in d); n = min(int(8 * hi) + 400, 60000); return np.linspace(1.05 / n, 1.05, n)
def minD(d):
    w = grid1(d); return (1 + curve_hat(1j * w, d).real).min()
def scaled(d, target):
    """stretch time until min Re D = target"""
    lo, hi = 1e-2, 1e3; g = lambda c: minD([(w, c * m, k) for w, m, k in d]) - target
    if g(hi) > 0: return None
    for _ in range(40):
        c = (lo * hi) ** .5; lo, hi = (c, hi) if g(c) > 0 else (lo, c)
    return [(w, lo * m, k) for w, m, k in d]
def root_for(d):
    """constructive converse: Re D(iw0) < 0 => z = x + i w0 with D(z)/z negative real, hence H(z) = 0 for F = -z/D(z)"""
    w = grid1(d); D = lambda z: 1 + curve_hat(z, d)
    w0 = w[np.argmin(D(1j * w).real)]; h = lambda x: (D(x + 1j * w0) / (x + 1j * w0)).imag
    lo, hi = 0.0, 1.0
    while h(hi) > 0: hi *= 2
    for _ in range(200):
        m = (lo + hi) / 2; lo, hi = (m, hi) if h(m) > 0 else (lo, m)
    z = lo + 1j * w0; F = -z / D(z); return z, F.real, abs(F.imag)
def job(seed):
    r = np.random.default_rng([7, seed]); n = bad = conv = cbad = p0 = 0
    for _ in range(150):
        d = scaled(rnd(r, 1.0), 10 ** r.uniform(-3, -1))
        if d is None: continue
        dv = rnd(r, mean(d) * 10 ** r.uniform(-1.5, 1.5)); p = 10 ** r.uniform(-2, 2) / mean(dv); F = 10 ** r.uniform(-3, 2)
        try: bad += unstable(F, d, p, dv) > 0; n += 1
        except OverflowError: continue
        dd = scaled(d, -0.05)
        if dd is None: continue
        z, F, e = root_for(dd); conv += 1
        cbad += not (z.real > 0 and F > 0 and e < 1e-9 * F and unstable(F, dd) >= 2)
    return n, bad, conv, cbad
if __name__ == "__main__":
    with Pool(3) as P: s = np.sum(P.map(job, range(12)), 0)
    print("(B) just holds, any p, P_v, F:", s[0], "cases, unstable", s[1], "| (B) fails: constructed unstable F without vaccination", s[2], "cases, failures", s[3])

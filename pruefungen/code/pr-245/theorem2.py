"""Theorem 2: S_fixed(F) <= S_V(F) at equal doses, for random protection curves and random interval distributions (atoms).
Also: is S_fixed monotone in F (only then the equilibrium is unique)? Does the claim fail without the condition on the loss rate?"""
import sys, numpy as np
from scipy.stats import gamma as Gam
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

class Table:
    """E and l(v) = int_0^v E for one curve and one F, on a grid; beyond the grid E = 0."""
    def __init__(s, sig, a, F, grad):
        h = np.diff(a); w = (sig[1:] + sig[:-1]) / 2
        if grad: s.E = np.exp(-F * np.concatenate([[0], np.cumsum(w * h)]))
        else:
            x = F * h; r = np.exp(-x); g = np.where(x > 1e-5, 1 - (1 - r) / np.where(x > 0, x, 1), x / 2); J = np.zeros_like(a)
            for j in range(len(h)): J[j + 1] = r[j] * J[j] + ((1 - r[j]) - g[j]) * sig[j] + g[j] * sig[j + 1]
            s.E = np.clip(1 - J, 0, 1)
        s.a = a; s.l = np.concatenate([[0], np.cumsum((s.E[1:] + s.E[:-1]) / 2 * h)])
    def el(s, v, p, c): return p @ np.interp(c * v, s.a, s.E, right=0), p @ np.interp(c * v, s.a, s.l)
    def S(s, F, D, v, p):
        lo, hi = 1e-6 / D, s.a[-1] / v.min()
        for _ in range(80):
            m = np.sqrt(lo * hi); e, l = s.el(v, p, m)
            if e * (1 + D) - D - D * l > 0: lo = m
            else: hi = m
        e, l = s.el(v, p, lo); return D * (1 - e) / (e * F), lo

def curve(kind, a, T):
    """protection curves with mean about T; kind: ifr (loss rate not falling), any (arbitrary falling), dfr (loss rate falling)"""
    if kind == "ifr":
        t = np.sort(rng.exponential(T, 3)); s = rng.exponential(1, 4) * 10**rng.uniform(-1.5, 1, 4) / T
        lam = s[0] * .3 + sum(s[i + 1] * (a > t[i]) for i in range(3)); L = np.concatenate([[0], np.cumsum((lam[1:] + lam[:-1]) / 2 * np.diff(a))])
        return np.exp(-L)
    if kind == "any":
        w = rng.dirichlet(np.ones(4)); t = rng.exponential(T, 4); k = 10**rng.uniform(-.3, 2, 4)
        return sum(wi * Gam.sf(a, ki, scale=ti / ki) for wi, ti, ki in zip(w, t, k))
    w = rng.uniform(.1, .95); t1 = T * 10**rng.uniform(-2, -.3); return w * np.exp(-a / t1) + (1 - w) * np.exp(-a / (T / (1 - w)))

one = np.array([1.0])
def compare(kind, grad, n):
    bad = 0; worst = 0; ex = None; mono = 0; tot = 0; mex = None
    for _ in range(n):
        T = 10**rng.uniform(-.5, 2.7); a = np.concatenate([[0], np.geomspace(1e-4 * T, 400 * T + 4000, 5000)]); sig = 1 - curve(kind, a, T)
        D = 10**rng.uniform(-1.5, .8) / T; m = rng.integers(2, 5); v = 10**rng.uniform(-1.5, 1, m); p = rng.dirichlet(np.ones(m)); v = v / (p @ v)
        prev = None
        for F in np.geomspace(1e-4 / T, 30, 12):
            t = Table(sig, a, F, grad); Sf, _ = t.S(F, D, one, one); Sv, _ = t.S(F, D, v, p); tot += 1
            d = Sf / Sv - 1
            if d > 1e-4: bad += 1
            if d > worst: worst, ex = d, (T, D, F, Sf, Sv)
            if prev is not None and Sf > prev * (1 + 1e-4): mono += 1; mex = mex or (T, D * T, F, prev, Sf)
            prev = Sf
    print(f"{kind:4s} {'gradual' if grad else 'all-or-nothing':15s} comparisons {tot}: S_fixed > S_V in {bad}, worst relative excess {worst:.2e} {ex if bad else ''} | S_fixed rising in F: {mono} {mex or ''}", flush=True)

if __name__ == "__main__":
    compare("ifr", False, 150); compare("any", True, 150); compare("ifr", True, 50)
    print("condition dropped (positive control):"); compare("dfr", False, 150); compare("any", False, 150)

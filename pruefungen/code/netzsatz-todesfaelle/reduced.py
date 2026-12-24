"""Reduced inequality (8) of SATZ.md, own code: random scan plus directed descent from the worst points.
Cost = exact worst case over T and over the chain (r free), computed on a grid, not the bound (5).
Usage: reduced.py SEED [old|jump]"""
import sys
import numpy as np
from scipy.optimize import minimize
np.seterr(all="ignore")
seed = int(sys.argv[1]); ctl = sys.argv[2] if len(sys.argv) > 2 else ""
rng = np.random.default_rng(seed)
h = lambda q: q - 1 - np.log(q)
f1 = lambda X: X - np.log1p(X)
sig = lambda t: 1 / (1 + np.exp(-t))


def slope(ze, l, n):
    b = 1 + n; p = 1 / (1 + l); m = b * (ze - 1); r = 1 - ze
    f = np.where((l <= .5) | (m <= 1), m / (1 + m), 1 - 1 / (2 * np.where(m > 0, m, 1)))
    if ctl == "old": f = m / (1 + m)
    a2 = (b * r - 1) / np.where(n > 0, n, 1)
    if ctl == "jump": a2 = np.where(b * r >= 1, r, -1)
    a = np.maximum(b * r * p, np.where(n > 0, a2, -1))
    g = np.where(ze > 1, p * f, -a / ze)
    return np.where(ze == 1, 0, np.where(n >= l, 1 - 1 / ze, g))


LO = np.array([-4, -4, -3, -7, -9, -12, -6, -9, -21.]); HI = np.array([4, 5, 3, 12, 6, 16, 28, 22, 9.])


def val(v):
    v = np.asarray(v); lo, hi = LO.reshape((9,) + (1,) * (v.ndim - 1)), HI.reshape((9,) + (1,) * (v.ndim - 1))
    return np.where(((v >= lo) & (v <= hi)).all(axis=0), raw(np.clip(v, lo, hi)), 1e3)


def raw(v):
    xs, xz, xA, ll, lnu, lzs, lps, lm, lk = v
    pass
    l = np.exp(ll); n = l * np.exp(lnu); b = 1 + n
    s = np.where(xs > 0, 1 + np.expm1(xs) / l, np.exp(-np.expm1(-xs)))
    ze = np.where(xz > 0, 1 + np.expm1(xz) / b, np.exp(-np.expm1(-xz)))
    zs = b * np.exp(lzs); ps = sig(lps)
    mx = np.minimum(1, b / (1 + zs)); mu = mx * sig(lm); k = mu + (1 - mu) * sig(lk)
    g = slope(ze, l, n)
    N = 1 - l * (s - 1) - zs * ((ze - 1) - ps * ze * g)
    # A: exact minimiser of (8) (terms p A + q/A - ln A), shifted by xA
    pp = 1 + mu * ((1 + zs) * (1 / s - 1) + l / s + (1 + l + zs) / ps)
    qq = np.maximum(mu * (l * s + (1 + l + zs) / ps + zs * ze * g), 0)
    A = (1 + np.sqrt(1 + 4 * pp * qq)) / (2 * pp) * np.exp(xA)
    X = abs(g) * np.maximum(N, 0)
    cost = np.where(g > 0, f1(np.sqrt(1 - k) * X), (1 - k) * f1(X))
    Y = b * (ze - 1) - n * (s - 1)
    E = h(A) + h(1 / s) + (1 / s - 1) * Y + g * (1 + Y - N) - cost + mu * ((1 + zs) * (1 / s - 1) * (A - ze) + l * (s - A)**2 / (s * A)
        + (1 + l + zs) * (1 - A)**2 / (ps * A) + (1 / A - 1) * zs * ze * g + g * (N - ze))
    rnd = 1e-14 * (1 + b * ze + n * s + abs(l * (s - 1)) * abs(g) + mu * (1 + zs) * (1 + ze + A) * (1 + 1 / s) + mu * (1 + l + zs) / ps * (A + 1 / A) + zs * ze * abs(g))
    size = np.minimum(1, (np.log(s) * np.maximum(1, np.minimum(1, l)))**2) + np.minimum(1, g * g) + np.minimum(1, np.log(A)**2)
    q = np.where((N >= 0) & (rnd < 1e-4 * size), (E + rnd) / size, np.inf)
    return np.where(np.isfinite(q), q, 1e3)


M = 400000; best = []; tot = bad = 0
for it in range(12):
    V = np.array([rng.uniform(-3, 3, M) * rng.choice([1, .3, .05], M), rng.uniform(-3, 4, M) * rng.choice([1, .3, .05], M), rng.normal(size=M) * rng.choice([1, .1, .01, 0], M),
                  rng.uniform(-5, 10, M), np.minimum(rng.uniform(-8, 4, M), np.where(rng.random(M) < .3, 0, 9)) , rng.uniform(-10, 14, M),
                  rng.uniform(-5, 25, M), rng.uniform(-8, 20, M), rng.uniform(-20, 8, M)])
    # A near its optimum for some
    V[2] *= rng.random(M) < .5
    c = rng.random(M) < .4                                  # corners: psi near 1, mu at its upper end, s = 1 + O(1/l)
    V[6] = np.where(c, rng.uniform(5, 28, M), V[6]); V[7] = np.where(c, rng.uniform(4, 22, M), V[7])
    V[0] = np.where(c & (rng.random(M) < .6), rng.uniform(.2, .8, M), V[0])
    q = val(V); tot += (q < 1e3).sum(); bad += (q < 0).sum()
    i = np.argsort(q)[:4]
    best += [(q[j], V[:, j]) for j in i]
best.sort(key=lambda t: t[0])
lo = best[0][0]; arg = best[0][1]
for q0, v0 in best[:14]:
    for _ in range(2):
        r = minimize(lambda v: float(val(v)), v0, method="Nelder-Mead", options=dict(maxiter=2500, maxfev=2500, xatol=1e-9, fatol=1e-14, adaptive=True))
        v0 = r.x
    if r.fun < lo: lo, arg = r.fun, r.x
print(f"reduced seed {seed} {ctl or 'theorem'}: {tot} points, violated {bad}, smallest random {best[0][0]:.2e}, after descent {lo:.2e}")
print("   at", np.array2string(arg, precision=3))

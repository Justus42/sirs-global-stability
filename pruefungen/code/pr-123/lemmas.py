"""Lemma 1 and Lemma 2: random search with climbing at 40 digits near the edges.  Control: 1.9 instead of 2 in Lemma 2, theta times 0.9."""
import numpy as np
import mpmath as mp
from scipy.optimize import minimize

rng = np.random.default_rng(4)
mp.mp.dps = 40


def sides(v, f1, f2, lib=mp):
    """logits -> P, s, t, s1; both differences divided by the sum of the absolute terms"""
    P = lib.exp(v[0])
    R = 1 + P
    s, t, s1 = (R / (1 + lib.exp(-q)) for q in v[1:])
    u, u1 = s - 1, s1 - 1
    H = P * (1 / s - 1 + lib.log(s))
    th = -f1 * P / R * lib.log((R - t) / P)
    p1 = [H, u / s * (t - 1), -th * (s - t)]
    p2 = [f2 * H, u * u / (2 * s), u * u1 / s, u1 * u1 / (2 * s1)]
    size = lambda p: sum(abs(q) for q in p) + lib.mpf(10) ** -30
    return sum(p1) / size(p1), sum(p2) / size(p2)


for name, f1, f2 in (("lemmas", 1, 2), ("control", mp.mpf("0.9"), mp.mpf("1.9"))):
    low, bad = [mp.inf, mp.inf], [0, 0]
    for k in range(260):
        v = np.r_[rng.uniform(-9, 9), rng.uniform(-14, 14, 3)]
        i = k % 2
        fl = lambda q: float(sides([mp.mpf(float(z)) for z in np.clip(q, -30, 30)], f1, f2)[i])
        z = minimize(fl, v, method="Nelder-Mead", options=dict(maxfev=220))
        low[i] = min(low[i], z.fun)
        bad[i] += z.fun < -1e-25
    print("%s: smallest (left - right)/size  Lemma 1 %.1e  Lemma 2 %.1e;  violated in %d and %d of 130 climbs" % (name, *low, *bad))

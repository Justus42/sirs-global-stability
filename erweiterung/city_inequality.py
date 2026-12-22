"""Minimise the one-city expression R of SATZ.md (parts B and C) by differential evolution.

R = q h(rho) + (1-x)(h(u/s)+h(1/u)) + x h(1/s) - k (rho-1)(tau-1),   k = theta (a*+y*),
over both share vectors (state and equilibrium), with q = theta (the boundary of the condition).
Reported: min R / (size of the deviation).  Control: q = theta/3, where negative values must appear.
"""
import sys
import numpy as np
from scipy.optimize import differential_evolution

h = lambda a: a - 1 - np.log(a)


def shares(v):
    w = np.exp(v - v.max(0))
    return w / w.sum(0)


def R(v, factor):
    st, eq = shares(v[:4]), shares(v[4:8])
    s, e, w, u = st / eq
    M = eq[1] + eq[2]
    th = eq[1] / M / (1 + np.exp(-v[8]))                     # 0 < theta < a*/(a*+y*)
    rho, tau = e / w, w / u
    r = factor * th * h(rho) + (1 - st[0]) * (h(u / s) + h(1 / u)) + st[0] * h(1 / s) - th * M * (rho - 1) * (tau - 1)
    dev = (s - 1) ** 2 + (e - 1) ** 2 + (w - 1) ** 2 + (u - 1) ** 2
    out = r / (th * eq[1:3].min(0) * dev / (1 + dev) + 1e-12)
    return np.where(dev < 1e-6, 1.0, out)


for factor in (1.0, 1 / 3):
    for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 4):
        for box in (4, 14):
            r = differential_evolution(lambda v: R(v, factor), [(-box, 0)] * 8 + [(-4, 30)], seed=seed, popsize=40,
                                       maxiter=1200, vectorized=True, updating="deferred", tol=0, polish=False)
            print(f"q = {factor:.2f} theta, box {box}, seed {seed}: min {r.fun:.4g}", flush=True)

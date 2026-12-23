"""Spot checks of BERICHT.md with own root counter: largest CV with instability, effect of vaccination, last unstable effort."""
import numpy as np, sys
from multiprocessing import Pool
from common import *
def cvmax(a):
    G, R0, s = a; best = 0.0                                # s = vaccination effort, same curve for vaccine
    f = lambda c: unstable(force(R0, gamma(G, c), s * (R0 - 1) / G), gamma(G, c), s * (R0 - 1) / G) > 0
    cs = np.arange(.03, .80, .01); u = [f(c) for c in cs]
    if not any(u): return 0.0
    j = max(np.nonzero(u)[0]); lo, hi = cs[j], cs[j] + .01
    for _ in range(6):
        m = (lo + hi) / 2; lo, hi = (m, hi) if f(m) else (lo, m)
    return lo
def last(a):
    G, cv, R0 = a; d = gamma(G, cv); S = 1 - np.geomspace(.03, 1e-4, 25)
    return [round(float(s), 5) for s in S if unstable(force(R0, d, s * (R0 - 1) / G), d, s * (R0 - 1) / G) > 0][-1:]
if __name__ == "__main__":
    with Pool(2) as P:
        T = [(G, R, 0) for G in (20, 52, 150, 450) for R in (1.28, 2, 3, 5, 8.2)]
        r = P.map(cvmax, T, 1)
        for k in range(0, 20, 5): print("table G", T[k][0], [round(100 * x, 1) for x in r[k:k + 5]])
        F = [(380, 1.28, 0), (760, 1.28, 0), (380, 1.5, 0), (760, 1.5, 0)]
        print("flu", list(zip(F, [round(100 * x, 1) for x in P.map(cvmax, F, 1)])))
        for G in (39, 52, 167):
            S = [0, .25, .5, .7, .8, .9, .95, .98]
            print("R0 8.2, G", G, "largest CV % by vaccination effort", list(zip(S, [round(100 * x, 1) for x in P.map(cvmax, [(G, 8.2, s) for s in S], 1)])), flush=True)
        L = [(380, .1, 3.), (380, .1, 5.), (380, .1, 8.2)]
        print("last unstable effort", list(zip(L, P.map(last, L, 1))))

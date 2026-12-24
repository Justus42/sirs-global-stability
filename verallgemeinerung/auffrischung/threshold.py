"""How regular must the intervals be, and how much must protection vary, for the equilibrium to be unstable?
For each biology and each cx: the largest cv (0.03 .. 1) for which some number of doses gives an unstable equilibrium.
Doses are scanned through the infected share, from 1 % to 100 % of its value without vaccination (36 steps).
Usage: threshold.py [leaky]"""
import sys
import numpy as np
from multiprocessing import Pool
from scipy.optimize import brentq
from model import City
LEAKY = "leaky" in sys.argv
CVS = (1, .7, .5, .4, .3, .25, .2, .15, .1, .05, .03)
CXS = (.25, .35, .5, .7, 1, 1.4, 2)
BIO = [(T, R0) for T in (182.5, 365, 730) for R0 in (1.5, 2, 3, 5, 8)]


def at_level(c, F):
    """equilibrium with force of infection F: solve for the mean interval M"""
    E, Q = c.Q(F)

    def f(M):
        G = c.G(M)
        return F / c.beta + (G * E).sum() / (c.R0 * (G * Q).sum()) - 1
    lo, hi = .02 * c.T, 30 * c.T
    if f(lo) * f(hi) > 0: return None
    M = brentq(f, lo, hi, xtol=1e-6)
    B = 1 / (c.R0 * (c.G(M) * Q).sum() * c.h)
    return dict(M=M, F=F, B=B, y=F / c.beta, doses=B - c.gamma * F / c.beta)


def job(a):
    T, R0, cx = a
    h = max(.5, T / 700)
    F0 = City(R0, T, cx, h=h, amax=60 * T, leaky=LEAKY).equilibrium(np.inf)["F"]
    for cv in CVS:
        # long enough for the longest interval; wide intervals need the longer tail
        c = City(R0, T, cx, cv=cv, h=h, leaky=LEAKY, amax=T * (60 if cv > .6 else 30))
        hit = []
        for q in np.geomspace(.01, .97, 36):
            e = at_level(c, q * F0)
            if e is None or e["M"] * (1 + 9 * cv) > c.n * h: continue
            if round(c.stability(e, pad=2 ** 17, want_root=False)[0]) > 0: hit.append(365 * e["doses"])
        if hit: return a, (cv, min(hit), max(hit))
    return a, None


if __name__ == "__main__":
    print("columns cx =", CXS, "; entry: largest unstable cv of the interval ('-' none from 0.03 on), [doses per year there]")
    with Pool(4) as p:
        it = p.imap(job, [(T, R0, cx) for T, R0 in BIO for cx in CXS], chunksize=1)
        for T, R0 in BIO:
            row = [next(it)[1] for _ in CXS]
            print(f"T={T:<6} R0={R0:<4}", " ".join(("-" if r is None else "{:.2f} [{:.2f}-{:.2f}]".format(*r)).center(18) for r in row), flush=True)

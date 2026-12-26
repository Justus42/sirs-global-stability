"""Gradual loss with a remainder q of susceptibility from the start. 7 days infectious. Everybody not infected is vaccinated.
Part 1: the counterexample does not disappear for short infection: growth per interval for M / D_I = 52 ... 13000, F M = 1.
Part 2: infected share (per cent) in equilibrium and growth rate per year at EQUAL doses per person-year:
  clock schedules (interval counted from the last infection or booster) with Gamma spread cv, and
  calendar (exact dates, not moved by infection). U = growing mode (waves).
Calendar growth: approximate characteristic equation in calendar_kernel.py, compared with the simulation in gradual_waves.txt.
This is a calculation in a simple model. No recommendation for real vaccination programmes."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from multiprocessing import Pool
from scipy.optimize import brentq
from gradual import make, city, at_interval, calendar_level, sigma
from calendar_kernel import finite
Y = 365.
SHAPES = [(.3, .9, .1, .2), (.2, .9, .2, .1), (.3, 1.1, .25, .2), (.5, .7, .1, .2), (.0, .9, .2, .2)]
# q, mean loss (yr), ct, R0, infected share under the calendar relative to no boosters
BIO = [b + (lv,) for b in ((.2, 2, .45, 3.), (.2, 5, .3, 3.), (.3, 1, .3, 2.5), (.0, 2, .3, 3.), (.4, 4, .45, 2.), (.1, 2, .7, 4.)) for lv in (.2, .5)]
CVS = (.02, .1, .2, .3, .5, 1.)
FINE = (.02, .05, .1, .15, .2, .25, .3, .35, .4, .45, .5, .6, .7, .85, 1.)


def persist(a):
    shape, ratio = a
    c, e = make(*shape, 7. * ratio, 1.)
    nz, z = c.stability(e, pad=2 ** 17)
    return c.R0, round(nz), z.real * c.D_I * ratio


def at_doses(q, th, ct, R0, cv, D):
    c = city(q, th * Y, ct, cv, 1 / D, R0=R0, cells=700)
    c0 = city(q, th * Y, ct, cv, 2.2 / D, R0=R0, cells=1540)           # grid long enough for all M considered
    f = lambda M: (lambda e: 1 / M - D if e is None else e["doses"] - D)(at_interval(c0, M))
    lo, hi = .5 / D, 1.02 / D
    if f(lo) < 0 or f(hi) > 0:
        return None
    M = brentq(f, lo, hi, xtol=1e-4)
    return c0, at_interval(c0, M)


def compare(b):
    q, th, ct, R0, lv = b
    none = at_interval(city(q, th * Y, ct, .5, 6 * th * Y, R0=R0, cells=3000), np.inf)
    F, n0 = lv * none["F"], 800
    g = lambda m: calendar_level(sigma((np.arange(n0) + .5) * m * Y / n0, q, th / m, ct, m * Y), m * Y / n0, F, 1 / 7., m * Y)
    grid = np.geomspace(.3 * th, 8 * th, 30)
    v = [g(m)[0] - R0 for m in grid]
    j = next(i for i in range(29) if v[i] > 0 >= v[i + 1])
    Mc = brentq(lambda m: g(m)[0] - R0, grid[j], grid[j + 1], xtol=1e-6)
    D, y = g(Mc)[1], F * 7 / R0
    n = 500
    s = sigma((np.arange(n) + .5) * Mc * Y / n, q, th / Mc, ct, Mc * Y)
    z = finite(s, F, Mc * Y, 1 / 7., R0)
    rows = {}
    for cv in sorted(set(CVS + FINE)):
        r = at_doses(q, th, ct, R0, cv, D)
        if r is None or r[1] is None:
            rows[cv] = None; continue
        nz, w = r[0].stability(r[1], pad=2 ** 17)
        rows[cv] = 100 * r[1]["y"], round(nz) > 0, w.real * Y if w is not None else np.nan
    st = [(v[0], cv) for cv, v in rows.items() if v and not v[1]]
    return b + (round(Mc, 2),), (D * Y, 100 * y, z.real * Y if z is not None else np.nan, rows, min(st) if st else None)


if __name__ == "__main__":
    print(__doc__)
    ratios = (52, 104, 260, 520, 1040, 2600, 13000)
    with Pool(4) as P:
        R = P.map(persist, [(s, r) for s in SHAPES for r in ratios], chunksize=1)
        print("\nPart 1. q, theta/M, ct, cv | R0 (last) | growth per interval for M/D_I =", ratios)
        for i, s in enumerate(SHAPES):
            r = R[i * len(ratios):(i + 1) * len(ratios)]
            print("  ", s, "| %.2f |" % r[-1][0], "  ".join("%+.2f%s" % (x[2], "U" if x[1] else " ") for x in r))
        print("\nPart 2. q, mean loss (yr), ct, R0, level, calendar interval (yr)")
        for b, r in P.imap(compare, BIO):
            D, y, g, rows, best = r
            sharp = rows[.02]
            print("  ", b, "doses/yr %.3f | calendar %.3f %% (%+.2f)" % (D, y, g), "| clock:", "  ".join("cv %g: " % cv + ("-" if not rows[cv] else "%.3f %% (%+.2f%s)" % (rows[cv][0], rows[cv][2], " U" if rows[cv][1] else "")) for cv in CVS),
                  "| best stable clock: " + ("none" if not best else "cv %g, %.3f %%, price against sharp %s, calendar against best stable clock %+.0f %%" % (best[1], best[0], "%+.0f %%" % (100 * (best[0] / sharp[0] - 1)) if sharp else "-", 100 * (y / best[0] - 1))), flush=True)

"""One city, 7 days infectious: infected share in the endemic equilibrium (per cent) at EQUAL
doses per person-year, and whether the equilibrium is locally stable. Everybody not infected is vaccinated, protected or not.
Columns: random intervals, Gamma spreads, "wait" (nobody before clock tau, constant rate afterwards), window = uniform
spread of exactly one own period, sharp = cv 0.02. U = growing mode (waves). "best stable": lowest infected share among
all stable schedules on a finer grid (Gamma cv 0.02..1, wait 0..0.98, window 0.05..1.5 periods), and the price against
"sharp". Last column: only unprotected people vaccinated (theorem 4 of ../auffrischung/SATZ.md), needs a test of protection.
This is a calculation in a simple model. No recommendation for real vaccination programmes."""
import sys
import numpy as np
from scipy.optimize import brentq
from multiprocessing import Pool
from schedule import City, YEAR
BIO = [(365., 2, 1.), (365., 2, .5), (365., 4, 1.), (730., 2, 1.), (730., 2, .5), (730., 4, .7), (1825., 2, 1.), (1825., 3, .5)]
LEAKY = "leaky" in sys.argv       # gradual loss: susceptibility 1 - P(a) for everybody at clock a
SHARE = (.35, .6)          # doses as a share of the doses at which sharp intervals would eradicate
FIX = [("gamma", 1.), ("gamma", .5), ("gamma", .2), ("gamma", .1), ("wait", .5), ("wait", .8), ("window", 1.), ("gamma", .02)]


def run(c0, fam, shape, D):
    s = shape
    if fam == "gamma" and shape > .4:                # long tail needs a longer grid
        c0 = City(c0.R0, c0.T, c0.cx, h=c0.T / 600, amax=100 * c0.T, leaky=c0.leaky)
    for _ in range(4 if fam == "window" else 1):     # window is measured in own periods, which depend on F
        c = c0.with_schedule(fam, s)
        e = c.for_doses(D)
        if e is None:
            return None
        if fam == "window":
            s = shape * 2 * np.pi / np.sqrt(e["F"] * c.gamma)
    if e["M"] < 0 or e["M"] * (1 + 9 * (s if fam == "gamma" else 1 - s if fam == "wait" else 0)) > c.n * c.h:
        return None
    return e["y"] * 100, round(c.stability(e, pad=2 ** 17, want_root=False)[0]) > 0


def job(a):
    (T, R0, cx), sh = a
    c0 = City(R0, T, cx, h=T / 1200, amax=30 * T, leaky=LEAKY)
    cs = c0.with_schedule("gamma", .02)
    Mc = brentq(lambda M: cs.dfe(M) - 1 / R0, .05 * T, 20 * T)
    D = sh / Mc
    none = c0.equilibrium(np.inf)
    out = [run(c0, f, s, D) for f, s in FIX]
    grid = [("gamma", s) for s in (.02, .05, .07, .1, .13, .16, .2, .25, .3, .4, .5, .7, 1)]
    grid += [("wait", s) for s in (.3, .5, .6, .7, .8, .85, .9, .95, .98)] + [("window", s) for s in (.05, .2, .4, .5, .6, .8, 1, 1.2, 1.5)]
    res = [(run(c0, f, s, D), f, s) for f, s in grid]
    st = sorted((r[0], f, s) for r, f, s in res if r and not r[1])
    tgt = max(0, (1 - 1 / R0 - D * c0.T) / (1 + c0.gamma * c0.T)) * 100
    return D * YEAR, none["y"] * 100, out, st[0] if st else None, tgt


if __name__ == "__main__":
    print(__doc__)
    print("gradual loss of protection" if LEAKY else "all-or-nothing protection")
    print("%-22s %6s %7s | " % ("T  R0  cx", "doses", "none") + " ".join(("%s %g" % f).center(11) for f in FIX) + " | best stable, price | unprotected only")
    jobs = [(b, s) for b in BIO for s in SHARE]
    with Pool(4) as p:
        for (b, s), (D, y0, out, best, tgt) in zip(jobs, p.imap(job, jobs)):
            sharp = out[-1][0]
            print("%-22s %6.3f %7.3f | " % ("%g  %g  %g" % b, D, y0) + " ".join(("-" if r is None else "%.3f%s" % (r[0], " U" if r[1] else "")).center(11) for r in out)
                  + " | %.3f %s %g, %+.1f %%" % (best[0], best[1], best[2], 100 * (best[0] / sharp - 1) + 0.) + (" | n/a" if LEAKY else " | %.3f" % tgt), flush=True)

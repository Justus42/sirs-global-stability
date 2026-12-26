"""How wide must the spread of the booster interval be? Test of the rule of thumb in SATZ.md, section 3:
stable if |chi(Omega)| < (F + m + w0) / (Omega Q_M), chi = characteristic function of the spread, own period 2 pi / Omega.
For each biology and 24 infection levels (doses): the largest spread that still gives a growing mode, scanned downwards.
sd: Gamma, entry = standard deviation / own period. window: uniform, entry = window width / own period.
Each entry: largest unstable value over all levels, value of the rule there, doses per person-year there."""
import numpy as np
from multiprocessing import Pool
from schedule import City, YEAR
BIO = [(T, R0, cx) for T in (365., 730., 1825., 3650.) for R0 in (2, 3, 5) for cx in (.5, 1.)]
GRID = {"sd": np.arange(.6, .009, -.02), "window": np.arange(2.0, .04, -.05)}


def rule(fam, theta, ratios):
    """largest ratio on the grid with |chi| >= theta (envelope for the uniform window)"""
    x = 2 * np.pi * ratios
    chi = np.exp(-x ** 2 / 2) if fam == "sd" else np.abs(np.sinc(ratios))
    ok = np.where(chi >= theta)[0]
    return ratios[ok[0]] if len(ok) else 0.


def job(a):
    (T, R0, cx), fam = a
    c0 = City(R0, T, cx, h=T / 1500, amax=22 * T)
    F0 = c0.equilibrium(np.inf)["F"]
    best = (0., 0., 0.)
    for q in np.geomspace(.03, .97, 24):
        F = q * F0
        per = 2 * np.pi / np.sqrt(F * c0.gamma)
        for r in GRID[fam]:
            if r <= best[0]:
                break
            c = c0.with_schedule(fam, r * per)
            e = c.at_level(F)
            if e is None or e["M"] < (.5 * r * per if fam == "window" else r * per):
                continue
            if round(c.stability(e, pad=2 ** 17, want_root=False)[0]) > 0:
                om, _, d = c.short_limit(e)
                QM = np.interp(e["M"], c.mid, c.Q(F)[1])
                best = (r, rule(fam, d / (om * QM), GRID[fam]), e["doses"] * YEAR)
                break
    return best


if __name__ == "__main__":
    print(__doc__)
    fams = ("sd", "window")
    with Pool(4) as p:
        it = p.imap(job, [(b, f) for b in BIO for f in fams])
        for b in BIO:
            print("T=%6.0f days R0=%g cx=%-4g" % b, "   ".join("%s: %.2f (rule %.2f, doses/yr %.2f)" % ((f,) + next(it)) for f in fams), flush=True)

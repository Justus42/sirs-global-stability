"""Single cases quoted in ../../pr-298.md.  usage: cases.py twofold | staged | rsv | boost | fine | author
Growth rate per year / frequency per year of the least stable oscillation."""
import os, sys
from agespec import *                     # first: it limits numpy to one thread
from scipy.ndimage import gaussian_filter
import mats
from worst import mat

E2 = np.r_[np.arange(0, 20, 2), np.arange(20, 71, 5)]           # classes used for single countries
SH = [.03 + 1j * w for w in (.4, .7, 1, 1.3, 1.6, 2, 2.5, 3.2)]


def prof(F):
    """susceptibility F at ages 0-1, infectiousness F at ages 2-3, otherwise 1"""
    s, i = np.ones(85), np.ones(85)
    s[:2], i[2:4] = F, F
    return s, i


def g(mod, C, R0, s=None, i=None, shifts=SH, full=False, width=1.0, el=3, sub=1):
    r = solve(mod, C, R0, s, i, width=width, s=el, sub=sub, shifts=shifts, k=3, full=full)
    e = r["ev"][abs(r["ev"].imag) > .15]
    z = e[np.argmax(e.real)]
    n = " (whole spectrum: %d eigenvalues right of 0)" % (r["ev"].real > 1e-8).sum() if full else ""
    return "%+.4f/%.2f%s%s" % (z.real, abs(z.imag), "" if r["ok"] else " NOT CONVERGED", n)


def refine(S, q, f, sig=0.):
    """contact density: smoothed over sig years, then interpolated linearly to classes of 1/f year"""
    if sig:
        S = np.exp(gaussian_filter(np.log(S), sig, mode="nearest"))
    n = len(S)
    x = np.clip((np.arange(n * f) + .5) / f - .5, 0, n - 1)
    j = np.minimum(x.astype(int), n - 2)
    R = np.zeros((n * f, n))
    R[np.arange(n * f), j] = 1 - (x - j)
    R[np.arange(n * f), j + 1] += x - j
    return (R @ S @ R.T) * np.repeat(q, f)[None] / f


def say(*a):
    print(*a, flush=True)


job = sys.argv[1] if __name__ == "__main__" else ""
if job == "twofold":
    P = mat("physical")
    for imm in (30, 130):
        for F in (1, 1.4, 1.5, 1.7, 2):
            say("physical, immunity", imm, "y, F", F, *["R0 %g: %s |" % (R, g(sirs(15, imm, 8), P, R, *prof(F))) for R in (1.98, 2.43, 2.8, 3.5, 4)])
    say("whole spectrum F 2, 30 y, R0 2.8:", g(sirs(15, 30, 8), P, 2.8, *prof(2), full=True))
    say("whole spectrum F 1.5, 130 y, R0 4:", g(sirs(15, 130, 8), P, 4, *prof(1.5), full=True))
    for m in ("polymod", "DE", "FI", "LU", "GB", "IT", "United-Kingdom", "Japan", "random"):
        say(m, "30 y, F 2:", *["R0 %g: %s |" % (R, g(sirs(15, 30, 8), mat(m), R, *prof(2))) for R in (1.98, 2.43, 2.8, 3.5)])
    b = lambda v, w: np.exp(np.convolve(np.pad(np.log(v), w, mode="edge"), np.ones(2 * w + 1) / (2 * w + 1), "valid"))
    say("F 2, 30 y, R0 2.8, steps blurred over 3 years:", g(sirs(15, 30, 8), P, 2.8, *[b(v, 1) for v in prof(2)]))
    _, q, S = mats.polymod(physical=True)
    say("half-year classes:", g(sirs(15, 30, 8), refine(S, q, 2), 2.8, *[np.repeat(v, 2) for v in prof(2)], width=.5, el=3))
    rng = np.random.default_rng(3)
    for imm, F, R in ((30, 2, 2.43), (30, 2, 2.8), (130, 1.5, 4)):
        v = [float(g(sirs(15, imm, 8), mats.polymod(physical=True, rng=rng)[0], R, *prof(F)).split("/")[0]) for _ in range(20)]
        say("participants redrawn:", imm, "y, F", F, "R0", R, "unstable", sum(x > 0 for x in v), "of 20")
elif job == "staged":                                          # infectious period in 4 stages, immunity in 1 or 2; nothing else varies with age
    for m, ph in (("DE", True), ("DE", False), (None, True), (None, False)):
        C = mats.polymod(m, physical=ph, edges=E2 if m else None)[0]
        for n, k in ((1, 1), (4, 1), (4, 2)):
            say(m or "all countries", "physical" if ph else "all contacts", "infectious stages", n, "immune stages", k, "15 d, 130 y:",
                *["R0 %g: %s |" % (R, g(sirs(15, 130, 8, stages=k, istages=n), C, R)) for R in (1.98, 2.2, 2.9, 4)])
    C, q, S = mats.polymod("DE", physical=True, edges=E2)
    M = sirs(15.5, 152, 5.64, stages=2, istages=4)
    say("worst: latency 5.64 d, 15.5 d, 152 y, R0 2.20:", g(M, C, 2.2, full=True))
    say("  finer numerics:", g(M, C, 2.2, el=5, sub=2), " half-year classes:", g(M, refine(S, q, 2), 2.2, width=.5, el=3))
    say("  one-year classes below 20:", g(M, mats.polymod("DE", physical=True)[0], 2.2), " five-year classes:", g(M, mats.polymod("DE", physical=True, edges=np.arange(0, 75, 5))[0], 2.2))
    rng = np.random.default_rng(5)
    v = [float(g(M, mats.polymod("DE", physical=True, edges=E2, rng=rng)[0], 2.2).split("/")[0]) for _ in range(20)]
    say("  participants redrawn: unstable", sum(x > 0 for x in v), "of 20, largest %+.4f median %+.4f" % (max(v), np.median(v)))
elif job == "rsv":                                             # full immunity for a fixed instead of a random time
    a = np.arange(85)
    s = np.where(a < 2, 1, .65)
    H = [.05 + 1j * w for w in (3, 4, 5, 6, 7, 8, 9, 10.5)]
    for (d, l, imm), m in (((7, 2.5, 230), "polymod"), ((7, 2.5, 230), "United-Kingdom"), ((10, 4, 160), "polymod")):
        for k in (1, 3, 6, 7, 10, 15):
            say(m, "infectious", d, "d, latency", l, "d, immunity", imm, "d in", k, "stages:", *["R0 %g: %s |" % (R, g(sirs(d, imm / 365, l, stages=k), mat(m), R, s, s, shifts=H, el=3)) for R in (1.4, 1.8, 2.4)])
elif job == "boost":
    for m in ("DE", "polymod", "physical", "LU"):
        say(m, "best values of Lavine 2013 (25.9 d, 34 y, 6.6):", *["R0 %g: %s |" % (R, g(sirs(25.9, 34, stages=2, boost=6.6), mat(m), R)) for R in (1.98, 2.2, 2.43, 3, 4, 6, 12, 16)])
    say("DE, R0 2.2, whole spectrum:", g(sirs(25.9, 34, stages=2, boost=6.6), mat("DE"), 2.2, full=True))
    rng = np.random.default_rng(1)
    v = [float(g(sirs(25.9, 34, stages=2, boost=6.6), mats.polymod("DE", edges=E2, rng=rng)[0], 2.2).split("/")[0]) for _ in range(20)]
    say("DE participants redrawn: unstable", sum(x > 0 for x in v), "of 20")
    say("everybody alike, 19.65 d, 17.15 y, boosting 5.51, R0 12.38:", g(sirs(19.649, 17.147, stages=2, boost=5.512), mat("random"), 12.384, full=True))
elif job == "fine":                                            # case of section 4 with other age resolutions
    M, R = sirs(19.6471, 17.0112, stages=2, boost=4.8592), 4.3933
    C, q, S = mats.polymod()
    say("as reported:", g(M, C, R), " whole spectrum:", g(M, C, R, full=True))
    say("classes of 1/2 and 1/3 year:", g(M, refine(S, q, 2), R, width=.5, el=3), g(M, refine(S, q, 3), R, width=1 / 3, el=3))
    say("contacts smoothed over 1, 2, 3 years:", *[g(M, refine(S, q, 1, x), R) for x in (1, 2, 3)])
    say("two-year classes below 20:", g(M, mats.polymod(edges=E2)[0], R), " five-year classes:", g(M, mats.polymod(edges=np.arange(0, 75, 5))[0], R))
    say("ten-year classes above 20:", g(M, mats.polymod(edges=np.r_[np.arange(20), np.arange(20, 71, 10)])[0], R), " age ranges of contacts spread evenly:", g(M, mats.polymod(spread=True)[0], R))
    say("everybody alike:", g(M, mat("random"), R), " no boosting:", g(sirs(19.6471, 17.0112, stages=2), C, R))
elif job == "author":                                          # the same cases with the program under review
    sys.path.insert(1, os.environ.get("PR298", "../../../verallgemeinerung/altersstruktur-kontakte/code"))
    import core
    o = lambda m, C, R, s=None, i=None: (lambda r: "%+.4f/%.2f unstable %d clean %s" % (r["z"].real, r["z"].imag, r["unstable"], r["count_ok"]))(core.analyse(m, C, R, s, i))
    P = mat("physical")
    say("F 2, 30 y, R0 2.43 and 2.8:", *[o(core.models("SEIRS", 365 / 15, 1 / 30, e=365 / 8), P, R, *prof(2)) for R in (2.43, 2.8)])
    say("F 1.5, 130 y, R0 4:", o(core.models("SEIRS", 365 / 15, 1 / 130, e=365 / 8), P, 4, *prof(1.5)))
    say("DE, boosting, Lavine 2013, R0 2.2:", o(core.models("SIRWS", 365 / 25.9, 1 / 34, nu=6.6), mat("DE"), 2.2))
    A, B, c, x0 = sirs(15.5, 152, 5.64, stages=2, istages=4)   # equal rates spread by 0.3 %: core.py needs distinct eigenvalues
    r = -np.diag(A).copy()
    r[2:6] *= 1 + .003 * np.array([-1.5, -.5, .5, 1.5]); r[6:] *= [.997, 1.003]
    A = -np.diag(r)
    A[[*range(2, 8), 0], range(1, 8)] = r[1:]
    say("DE physical, staged periods, R0 2.20:", o((A, B, c, x0), mats.polymod("DE", physical=True, edges=E2)[0], 2.2))

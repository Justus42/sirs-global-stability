"""Floating point checks around the theorems.  Usage: checks.py limit|same|variantK|robust|contacts|groups"""
import sys, time
from core import *
EX = {"M10": ([2, 2, 71], [4, 3, 1], [1, 4, 1], .1, 52, .03), "M5": ([1.5, 1.5, 72], [5, 3, 1], [1, 5, 1], .2, 52, .05),
      "M2": ([1, 1, 73], [15, 6, 1], [1, 15, 1], .5, 52, .04)}


def lead(a, ys=np.geomspace(.3, 14, 14), usual=True, k=4):
    c = [abs(char(1j * y, *a, usual=usual)) for y in ys]; b = None
    for q in np.argsort(c)[:k]:
        z = newton(1j * ys[q], *a, usual=usual, it=20)
        if z is not None and abs(z.imag) > .05 and (b is None or z.real > b.real): b = z
    return b


what = sys.argv[1]
if what == "limit":       # b constant, H = 1,20,1 with JUMPS: instability persists for ever shorter infections
    # g chosen so that the age 1 is about half an odd number of periods; J* and H fixed
    for m in (1, 3, 5, 7):
        best = None
        a0 = lambda g: ([1, 1, 73], .2, g, .1, [1, 20, 1])
        for g in 52 * m * m * np.linspace(.8, 1.2, 5):
            for f in (.94, 1, 1.06):
                z = newton(1j * np.pi * m * f, *a0(g))
                if z is not None and (best is None or z.real > best[1].real): best = (g, z)
        print(f"b constant, H jumps 1-20-1, 10 years: infection {365/best[0]:.2f} days, z = {best[1]:.4f}")
if what in ("same", "variantK"):   # random searches, no optimisation: how many unstable cases?
    rng = np.random.default_rng(3); t = time.time(); tot = bad = 0; worst = -9
    import core; base = core._mats; kap = [0.]
    def m(z, d, lam, g, w, H, usual):
        M = base(z, d, lam, g, w, H, usual); M[:, 5, 5] = M[:, 6, 6] = -kap[0]; return M
    core._mats = m
    while time.time() - t < 50:
        d = np.exp(rng.normal(size=5) * .8 + .3); d = np.append(d, max(75 - d.sum(), 5)); w = np.exp(rng.uniform(-4, 0)); g = np.exp(rng.uniform(2.6, 4.8))
        b = np.exp(rng.normal(size=6) * 1.5)
        if what == "same":        # infectiousness a non-decreasing function of susceptibility: here H = b^power
            H, u = b ** rng.uniform(.3, 3), True
        else:                     # variant K with H e^{-w a} non-increasing steps, g constant: Theorem 1 applies
            H, u = np.exp(-np.cumsum(rng.exponential(size=6) * rng.choice([.1, 1.]))), False; kap[0] = w
        J = np.exp(rng.uniform(-4, 1)) / b.max()
        z = lead((d, J * b, g, w, H), usual=u, k=2)
        if z is None: continue
        tot += 1; bad += z.real > 0
        if z.real / abs(z.imag) > worst: worst = z.real / abs(z.imag); w0 = (z, d, b, H, w, g, J)
    print(what, "cases", tot, "unstable", bad, "largest Re/Im", round(worst, 4), "worst:", *[np.round(x, 3) for x in w0])
if what == "robust":
    for k, (d, b, H, w, g, J) in EX.items():
        for lab, gg, f in (("7 days", 52, 1), ("14 days", 365 / 14, 1), ("21 days", 365 / 21, 1), ("J* x 2", 52, 2)):
            print(k, lab, "unstable eigenvalues:", count(d, f * J * np.array(b, float), gg, w, H, n=500))
if what == "contacts":
    c = np.array([10.21, 14.81, 18.22, 17.58, 13.57, 14.14, 13.83, 12.30, 9.21, 6.89])   # figures as given in the PR, NOT verified
    for T in (50, 10, 2, 1):
        for days in (7, 14):
            for J in (.25, 1, 3): print(T, days, count([5] * 4 + [10] * 6, J / T * c / 13.4, 365 / days, 1 / T, c, n=300)[0], end="; ")
    print("\nT up to which growth 0-4 -> 5-9 / 0-4 -> 10-14 stays below 2/T:", 2 * 5 / np.log(c[1] / c[0]), 2 * 10 / np.log(c[2] / c[0]))
if what == "groups":              # eight groups, pattern of the PR's search file, contrast K scaled by powers
    for T, d, lb, K0, Ks, J in ((2, [.75, .25, .81, .82, .25, .73, 71.39], [.605, .076, .29, .605, .076, .294, .076], 8, (8, 7, 6.5, 6), .076),
                             (10, [1.6, .3, 1.7, 1.6, .3, 1.5, 68.], [.13, .04, .08, .13, .04, .1, .04], 3.25, (3, 2.75, 2.5, 2.25), .04)):
        lb = np.array(lb) / lb[1]
        for K in Ks:
            b = lb ** (np.log(K) / np.log(lb.max())); best = None
            for jj in J * np.geomspace(.6, 2.5, 9):
                for sc in (.8, .9, 1., 1.1):
                    dd = np.array(d); dd[:-1] *= sc; dd[-1] = 75 - dd[:-1].sum()
                    z = newton(2j * np.pi / (2 * (dd[0] + dd[1])) , dd, jj * b, 52, 1 / T, [1, 1, K, 1, 1, K, 1], it=15)
                    if z is not None and (best is None or z.real > best[0].real): best = (z, jj, sc)
            print("T", T, "K", K, best)

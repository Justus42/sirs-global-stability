"""Where the plain-language versions of theorems 1 and 2 need their conditions."""
import itertools, numpy as np
from multiprocessing import Pool
from scipy.stats import gamma as Gam
from city import City, Curve

print("A. Theorem 2 without 'loss rate does not fall': all-or-nothing, equal doses, fixed against random intervals. Closed form, 40 digits")
from decimal import Decimal as mpf, getcontext
getcontext().prec = 40; exp = lambda x: x.exp()


def balance(w, lam, R0, D, fixed):
    """P = sum w_i exp(-lam_i a). Unknowns F and the interval; E and its integral are sums of exponentials."""
    def el(F, M):
        c = [wi * li / (F - li) for wi, li in zip(w, lam)]
        terms = [(wi + ci, li) for wi, ci, li in zip(w, c, lam)] + [(-sum(c), F)]
        if fixed: return sum(k * exp(-r * M) for k, r in terms), sum(k * (1 - exp(-r * M)) / r for k, r in terms)
        return sum(k / (1 + r * M) for k, r in terms), sum(k * M / (1 + r * M) for k, r in terms)
    def interval(F):
        lo, hi = mpf(10)**-6, 60 / D + 60 / F
        for _ in range(100):
            m = (lo * hi).sqrt(); e, l = el(F, m); lo, hi = (m, hi) if e * (1 + D) - D - D * l > 0 else (lo, m)
        return lo
    lo, hi = mpf(10)**-7, mpf(R0 - 1)
    for _ in range(80):
        F = (lo * hi).sqrt(); M = interval(F); e, l = el(F, M); S = D * (1 - e) / (e * F)
        lo, hi = (F, hi) if S > 1 / mpf(R0) else (lo, F)
    return F / R0, M


def case(a):
    R0, (w1, t1, t2), DT = a; T = w1 * t1 + (1 - w1) * t2
    w = (mpf(str(w1)), 1 - mpf(str(w1))); lam = (1 / mpf(str(t1)) + mpf(10)**-15, 1 / mpf(t2)); D = mpf(str(DT)) / mpf(str(T))
    y0, M0 = balance(w, lam, R0, D, True); y1, M1 = balance(w, lam, R0, D, False)
    return (float(y0 / y1 - 1), R0, w1, t1, t2, DT, float(100 * y0), float(100 * y1), float(M0), float(M1)) if y1 > mpf('1e-6') else None

grid = list(itertools.product((2, 3, 5, 8), ((.3, 1, 52), (.5, 1, 52), (.5, 4, 104), (.3, 4, 104), (.7, 2, 260)), (.02, .1, .3, 1)))
with Pool(4) as p: found = [f for f in p.map(case, grid) if f and f[0] > 0]
found.sort(reverse=True); print("  fixed intervals have MORE infected in", len(found), "of 80 cases; columns: excess, R0, w, t1, t2, D*T, infected % fixed / random, intervals")
for f in found[:6]: print("   ", *[f"{v:.5g}" for v in f])
print("  smallest R0 with an excess:", min(f[1] for f in found) if found else None)
print("B. Theorem 1 without Gamma: half of the people protected for t, half for 19t/3 (each +-3 %), random intervals")
k = 1000
for t in (10, 25, 50, 100):
    P = lambda a: .5 * Gam.sf(a, k, scale=t / k) + .5 * Gam.sf(a, k, scale=19 * t / 3 / k)
    x = np.linspace(0, 8 * t, 200001); h = x[1]; m1 = P(x).sum() * h - h / 2; m2 = 2 * (x * P(x)).sum() * h; w = 1.5 * np.pi / t
    B = 1 + ((P(x) * np.cos(w * x)).sum() - .5) * h
    for R0 in (1.5, 3, 6):
        for M in (30 * t, 200 * t):
            c = City(Curve(func=P), 1, False, R0, n=12000); e = c.eq_interval(M)
            if e: print(f"  t={t} R0={R0} mean interval {M}: spread of protection {np.sqrt(m2/m1**2-1):.3f}, (B) at 3pi/2t: {B:+.2f}, infected {100*e['y']:.3f} %, zeros right {c.unstable(e)}")

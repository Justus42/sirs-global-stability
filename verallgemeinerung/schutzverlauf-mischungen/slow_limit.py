"""Limit case that looked suspicious: a rare class with very long protection (weight -> 0, mean protection theta stays), the others return after
mean time k (k = 0: at once). On the slow time scale S = A - (1+k) y, A' = (1-A)/theta - y. (*) holds in the limit if for every A there is a
number p with  T y (1-rho/S) - (1-rho) ln(S/rho) + p((1-A)/theta - y) <= 0 for all y.
Printed: largest gap over A, divided by T; negative means such a p exists for every A on the grid (floating point, hint only)."""
import numpy as np
q = np.r_[0, np.geomspace(1e-9, .5, 3000), 1 - np.geomspace(1e-9, .5, 3000)[::-1]]
def gap(A, rho, th, k):
    T = 1 + k + th; y = q * A / (1 + k); S = A - (1 + k) * y
    f = T * y * (1 - rho / S) - (1 - rho) * np.log(S / rho); d = (1 - A) / th - y
    hi = np.min(np.where(d > 0, -f / np.where(d > 0, d, 1), np.inf)); lo = np.max(np.where(d < 0, f / np.where(d < 0, -d, 1), -np.inf))
    return (lo - hi) / T
rhos = (.9, .5, .2, .1, .03, .01, .001, 1e-5); worst = -np.inf
for k in (0, 1):
    for th in (.3, 1, 3, 10, 30, 100, 1000, 1e5):
        g = [max(gap(A, r, th, k) for A in np.geomspace(r * 1e-3, 1 - 1e-6, 400)) for r in rhos]; worst = max(worst, max(g))
        print('k=%d theta=%-7g' % (k, th), *('rho=%g:%+.1e' % z for z in zip(rhos, g)))
print('largest gap:', '%+.1e' % worst)

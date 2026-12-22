"""Condition (H4) / Theorem 13 of arXiv 2109.05122 (quoted there from Lu and Lu 2017, Theorem 2.6).

1. The linear counterexample of SATZ.md section 4, with rational bounds instead of floating point.
2. A nonlinear autonomous system that satisfies (H1)-(H4) and has a periodic orbit, so the quoted theorem itself fails:
     u' = g(rho) u - v,  v' = g(rho) v + u,  w' = -L w,   rho = u^2 + v^2,  g = (rho - 1)(2 - rho),  L = 200.
   P(x) = 1 + chi(rho) (P0(theta) - 1), chi(1) = 1, chi = 0 away from rho = 1. Only P on the three limit sets matters.
   The proof is by hand in pruefungen/pr-073.md; this script evaluates the averages.
"""
from fractions import Fraction as Fr

import numpy as np


def exp_bounds(x, n=60):
    """rational lower and upper bound of exp(x) for 0 <= x < 20"""
    x, term, s = Fr(x), Fr(1), Fr(1)
    for k in range(1, n):
        term *= x / k
        s += term
    return s, s + term * 2 * x / n


# 1. phase 1 (time 1/100): w1' = -990 w1 + 1000 w2, w2' = -11 w2.  phase 2 (time 99/100): w1' = 10 w1, w2' = -11 w2
rows = [Fr(1, 100) * 10 + Fr(99, 100) * 10 + 1 * (-11)] * 2
print('row averages', [str(z / 2) for z in rows])
lo = Fr(1000, 979) * (1 / exp_bounds(Fr(11, 100))[1] - 1 / exp_bounds(Fr(99, 10))[0])   # w1 after phase 1, w2(0) = 1
gain = (lo * exp_bounds(Fr(99, 10))[0]) ** 2
print('for w >= 0 the solution grows per period at least by the factor', float(gain), ' > 3*10^8:', gain > 3 * 10 ** 8)

# 2.
L = 200.0


def J2(th, rho):
    x = np.sqrt(rho) * np.array([np.cos(th), np.sin(th)])
    g, dg = (rho - 1) * (2 - rho), 3 - 2 * rho
    return g * np.eye(2) + 2 * dg * np.outer(x, x) + np.array([[0, -1], [1, 0]])


def compound2(th, rho):
    j = J2(th, rho)
    out = np.zeros((3, 3))                        # basis uv, uw, vw
    out[0, 0], out[1:, 1:] = np.trace(j), j - L * np.eye(2)
    return out


def P0(th):
    k, x = int(th // (np.pi / 2)) % 4, th % (np.pi / 2)
    p, psi = np.ones(2), 0.0
    if k == 0:
        p[0] += 3 * np.sin(2 * x) ** 2
    if k == 2:
        p[1] += 3 * np.sin(2 * x) ** 2
    if k in (1, 2, 3):
        psi = np.pi / 2 * {1: np.sin(x) ** 2, 2: 1.0, 3: np.cos(x) ** 2}[k]
    M = np.eye(3)
    M[:2, 0], M[:2, 1] = p, (-np.sin(psi), np.cos(psi))
    return M


def rowsums(B):
    return np.diag(B) + np.abs(B).sum(1) - np.abs(np.diag(B))


n = 40000
ths = (np.arange(n) + .5) * 2 * np.pi / n
avg, mx, W, dets = 0, 0, np.eye(3), []
for th in ths:
    P, h = P0(th), 1e-6
    Pi = np.linalg.inv(P)
    B = (P0(th + h) - P0(th - h)) / (2 * h) @ Pi + P @ compound2(th, 1.0) @ Pi
    avg, mx = avg + rowsums(B) / n, mx + rowsums(B).max() / n
    dets.append(np.linalg.det(P))
print('orbit rho = 1: averages of the three row sums', np.round(avg, 2), ' average of their maximum', round(mx, 2))
print('  min det P0', round(min(dets), 3), ' growth exponent of the uv component (exact): trace J2 =', round(np.trace(J2(.3, 1.)), 12))
print('orbit rho = 2, P = 1:', np.round(np.mean([rowsums(compound2(t, 2.0)) for t in ths[::40]], 0), 2),
      '  origin, P = 1:', rowsums(compound2(0, 0.0)))

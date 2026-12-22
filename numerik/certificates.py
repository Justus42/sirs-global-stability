"""Exact proof that no weights work, for one parameter set (standard library only).

Input: parameters and states s_k with multipliers lam_k >= 0 (as found by
weights.py). If sum_k lam_k phi_m(s_k) > 0 for each of the 3n weight columns m,
then for all weights w >= 0, w != 0, V'(s_k) > 0 at one of the states.

All parameters and states are read as exact rationals. The equilibrium is
enclosed in a box [lo, hi]: F(y)_i = g_i/(gamma_i + (1+gamma_i/delta_i) g_i),
g = W y, is increasing, so F(lo) >= lo and F(hi) <= hi give a fixed point in the
box; the endemic equilibrium is unique. phi is affine in (x*, y*, z*), so its
exact lower bound over the box is elementary.
"""
from fractions import Fraction as Q


def enclose(W, g, d, y_approx, eps=Q(1, 10**9)):
    """Box around y*, contracted by iterating F with outward rounding."""
    n = len(g)
    grid = 10**40

    def F(y):
        out = []
        for i in range(n):
            G = sum(W[i][j] * y[j] for j in range(n))
            out.append(G / (g[i] + (1 + g[i] / d[i]) * G))
        return out

    lo = [Q(v) * (1 - eps) for v in y_approx]
    hi = [Q(v) * (1 + eps) for v in y_approx]
    ok = all(a >= b for a, b in zip(F(lo), lo)) and all(a <= b for a, b in zip(F(hi), hi))
    if not ok:
        return None
    for _ in range(60):
        lo = [Q(int(v * grid), grid) for v in F(lo)]
        hi = [Q(int(v * grid) + 1, grid) for v in F(hi)]
    return lo, hi


def lower_product(coef, lo, hi):
    return min(coef * lo, coef * hi)


def verify(W, gamma, delta, y_approx, cert_y, cert_z, multipliers):
    """Return (True, smallest lower bound) if the certificate is valid."""
    W = [[Q(v) for v in r] for r in W]
    g, d = [Q(v) for v in gamma], [Q(v) for v in delta]
    n = len(g)
    box = enclose(W, g, d, [float(v) for v in y_approx])
    if box is None:
        return False, "no enclosure"
    ylo, yhi = box
    zlo = [g[i] * ylo[i] / d[i] for i in range(n)]
    zhi = [g[i] * yhi[i] / d[i] for i in range(n)]
    xlo = [1 - yhi[i] - zhi[i] for i in range(n)]
    xhi = [1 - ylo[i] - zlo[i] for i in range(n)]
    total = [Q(0)] * (3 * n)
    for yk, zk, lam in zip(cert_y, cert_z, multipliers):
        lam = Q(lam)
        y, z = [Q(v) for v in yk], [Q(v) for v in zk]
        x = [1 - y[i] - z[i] for i in range(n)]
        if lam < 0 or min(y) <= 0 or min(z) <= 0 or min(x) <= 0:
            return False, "state or multiplier not admissible"
        for i in range(n):
            inf = x[i] * sum(W[i][j] * y[j] for j in range(n))
            xdot, zdot = d[i] * z[i] - inf, g[i] * y[i] - d[i] * z[i]
            ydot = inf - g[i] * y[i]
            total[i] += lam * (x[i] * xdot + lower_product(-xdot, xlo[i], xhi[i]))
            total[n + i] += lam * (z[i] * zdot + lower_product(-zdot, zlo[i], zhi[i]))
            total[2 * n + i] += lam * (ydot + lower_product(-ydot / y[i], ylo[i], yhi[i]))
    return min(total) > 0, float(min(total))

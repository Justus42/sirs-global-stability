"""Floating point check of El-Doma 2006, Theorem 9 (SIR case: q = 0, delta = 0, nu = 0, eps = 0).

Constant k1 = 1, constant recovery g, all infectivity in a continuous bump around age 1 (raised cosine,
half width h). Only H = c * k2 * pi enters, so the death rate can be any that El-Doma allows.
Steady state:  1 = int H(a) int_0^a exp(-g(a-s)) u(s) ds da,  u(s) = exp(-L s).
Equation (5.14):  1 = int H(a) int_0^a exp(-(x+g)(a-s)) u(s) [1 - L int_0^s exp(-x(s-t)) dt] ds da.
A root x with positive real part contradicts Theorem 9.
"""
import numpy as np


def E(z, a):  # int_0^a exp(-z s) ds, for all ages a at once
    return a if abs(z) < 1e-12 else (1 - np.exp(-z * a)) / z


def inner(x, g, L, a):
    """int_0^a exp(-(x+g)(a-s)) exp(-L s) [1 - L (1 - exp(-x s))/x] ds, in closed form (x != 0)."""
    m = np.exp(-(x + g) * a)
    return m * ((1 - L / x) * E(L - x - g, a) + (L / x) * E(L - g, a))


def setup(g, L, h, n=4001):
    a = np.linspace(1 - h, 1 + h, n)
    w = np.full(n, a[1] - a[0]); w[0] = w[-1] = w[0] / 2
    H = w * (1 + np.cos(np.pi * (a - 1) / h))
    stat = np.exp(-g * a) * E(L - g, a)
    H /= H @ stat                       # steady state holds
    R0 = H @ E(g, a)
    return a, H, R0


def F(x, g, L, a, H):
    return H @ inner(x, g, L, a) - 1


def newton(x, *p):
    for _ in range(60):
        d = 1e-6
        if not -20 < x.real < 60:          # ran away, no root found from this start
            return -99 + 0j, 1.0
        step = F(x, *p) / ((F(x + d, *p) - F(x - d, *p)) / (2 * d))
        x -= step
        if abs(step) < 1e-12:
            break
    return x, abs(F(x, *p))


def zeros_right(p, R=60.0, n=6000):
    """Winding number of F along the boundary of {0 < Re x < R, |Im x| < R} (R = 60)."""
    s = np.linspace(-R, R, n)
    e = 1e-9
    left = e + 1j * s[::-1]
    bottom = np.linspace(e, R, n) - 1j * R
    right = R + 1j * s
    top = np.linspace(R, e, n) + 1j * R
    v = np.array([F(x, *p) for x in np.concatenate([left, bottom, right, top])])
    d = np.angle(np.roll(v, -1) / v)
    return d.sum() / (2 * np.pi), abs(d).max()


for g, L, h in [(5, 1, .1), (10, 1, .1), (20, 1, .1), (20, 2, .1), (40, 1, .1), (20, .05, .1)]:
    a, H, R0 = setup(g, L, h)
    p = (g, L, a, H)
    best = max((newton(x0, *p) for x0 in [r + 1j * i for r in (0, 1) for i in np.arange(1, 16)]),
               key=lambda t: t[0].real if t[1] < 1e-9 and t[0].imag > .1 else -99)
    N, jump = zeros_right(p)
    print(f"g={g} L={L} h={h} R0={R0:.3f}: rightmost complex root found {best[0]:.5f} (residual {best[1]:.0e}),"
          f" zeros with Re>0 by winding number {N:.3f} (largest step {jump:.2f} rad)")

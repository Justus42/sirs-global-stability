"""Numerical check of the explicit wave (no proof): closed form of C, end values m = 0 and 1, both equations of the model."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ellipe, ellipeinc, ellipj, ellipk, ellipkinc


def parts(phi, m):
    s, c = np.sin(phi), np.cos(phi)
    d = np.sqrt(1 - m * s * s)
    b = ellipkinc(phi, m)
    return s, c, d, b, b * (1 - m * s**4) / (2 * s * c * d)


def closed(phi, m):
    _, _, _, b, a = parts(phi, m)
    return a - a * a + b * (b - ellipeinc(phi, m))


for phi in (1.0, np.pi / 3, 1.2, 1.4):
    s = np.sin(phi)
    w = np.arctanh(s) * (1 - s * s) / (2 * s)
    print(f"phi={phi:.4f}: C(0)={closed(phi, 0):.4f}  C(1)={closed(phi, 1):.4f}  w-w^2={w - w * w:.4f}")
    m = brentq(lambda m: closed(phi, m), 0, 1, xtol=1e-15)
    s, c, d, b, a = parts(phi, m)

    def U(t):
        x, y = (ellipj(b * (t + h), m)[0] for h in (-0.5, 0.5))
        return b / (2 * s * c * d) * (1 - m * s * s * x * x) * (1 - m * s * s * y * y)

    K = ellipk(m)
    p = 2 * K / b
    M = p * a * a - 2 * b * (K - ellipe(m))
    prod = max(abs(U(t) * U(t - 1) - a * a + b * b * m * ellipj(b * (t - 0.5), m)[0] ** 2) for t in np.linspace(0, p, 50))
    for n in (1, 2, 3):
        R, r = n * M, n * p - 1
        J = lambda t: U(t) * U(t - 1) / R
        err = 0
        for t in (0.1, 1.234, 2.9):
            cut = [t - r + i for i in range(1, int(r) + 1)]
            prot = quad(J, t - r, t, points=cut, limit=400, epsabs=1e-12)[0]
            err = max(err, abs(1 - prot - U(t) / R), abs(R * quad(J, t - 1, t, epsabs=1e-13)[0] - U(t - 1)))
        print(f"  n={n} m={m:.5f} r={r:.4f} R0={R:.4f} period={p:.4f} S {U(K / b) / R:.4f}..{U(0) / R:.4f} (equilibrium {1 / R:.4f})"
              f"  swing {U(0) / U(K / b):.3f} = {((d + c - c * d) / (d - c + c * d)) ** 2:.3f}  errors {err:.0e} {prod:.0e}")

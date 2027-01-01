"""Reviewer check of the comparison 'sudden' against 'gradual' (pull request 420), floating point, own method:
zeros with positive real part are counted by the argument principle on the imaginary axis, and the gradual case is discretised
in time with transforms of exp(-F Gamma) by Gauss quadrature (no use of the author's code)."""
import numpy as np
from scipy.special import gammaincc, gammainc
from scipy.optimize import brentq

x0, g0 = np.polynomial.legendre.leggauss(8)


def nodes(k, T, cells=1500):
    A = T * (1 + 15 / np.sqrt(k) + 15 / k); e = A * np.linspace(0, 1, cells + 1)**1.3
    h = np.diff(e)[:, None] / 2; return (e[:-1, None] + h + h * x0).ravel(), (h * g0).ravel(), A


def make(k, T, R0, m, kind):
    lam = lambda z: (1 - (1 + z / m)**(-m)) / z
    if kind == 'jump':
        F = (R0 - 1) / (1 + T)
        return lambda z: (1 + F * (1 - (1 + z / m)**(-m) * (1 + z * T / k)**(-k)) / z - lam(z)) / (1 + z)
    a, w, A = nodes(k, T); gam = gammainc(k, a * k / T)
    # Gamma(a) = a - int_0^a Q(k, kx/T) dx in closed form
    Gam = a - (a * gammaincc(k, a * k / T) + T * gammainc(k + 1, a * k / T)); end = A - T
    mass = lambda F: 1 + w @ np.exp(-F * Gam) + np.exp(-F * end) / F
    F = np.exp(brentq(lambda t: np.exp(t) * mass(np.exp(t)) - R0, -14, 8)); sv = np.exp(-F * Gam); te = np.exp(-F * end)

    def D(z):                                                 # G^ - F lam K^, K^ = int S(v) h(v) dv, h' = gamma - z h
        up = w * sv * np.exp(-z * a); gh = up.sum() + te * np.exp(-z * A) / (F + z)
        # tail sums of S(v) exp(-zv): cell by cell, inside a cell by the 8-point interpolatory rule
        c = up.reshape(-1, 8); after = np.r_[np.cumsum(c.sum(1)[::-1])[::-1][1:], 0][:, None] + te * np.exp(-z * A) / (F + z)
        inner = (c / w.reshape(-1, 8) * (w.reshape(-1, 8).sum(1, keepdims=True) / 2)) @ PART.T
        K = (w.reshape(-1, 8) * gam.reshape(-1, 8) * np.exp(z * a).reshape(-1, 8) * (after + inner)).sum() + te / (F * (F + z))
        I = (1 + z / m)**(-m)
        return (1 - I) / z + I * gh - F * lam(z) * K
    return D


# PART[i, j] = int_{x_i}^1 (Lagrange polynomial j), on [-1, 1]
V = np.vander(x0, 8, increasing=True); PART = np.array([[(1 - xi**(r + 1)) / (r + 1) for r in range(8)] for xi in x0]) @ np.linalg.inv(V)


def count(D, top=60., n=2500):
    w = np.r_[np.logspace(-5, np.log10(top), n)]; v = np.array([D(1j * y) * (1 + 1j * y) for y in w])
    ph = np.unwrap(np.angle(v)); assert abs(v[-1] / v[-1].real - 1) < .1          # (1+z) D is nearly a positive constant there
    return int(round(-(ph[-1] - ph[0]) / np.pi))


if __name__ == '__main__':
    for T, R0, m, kind, ks in ((20, 3, 1, 'gradual', (4, 5, 6)), (20, 3, 1, 'jump', (12, 15, 17, 20)), (100, 1.5, 4, 'gradual', (2, 3, 6, 8, 20, 40)),
                               (50, 2, 4, 'gradual', (3, 4, 5, 6, 12, 16, 20)), (50, 5, 4, 'gradual', (40, 80))):
        print(f'T={T} R0={R0} m={m} {kind}: zeros with Re z > 0:', {k: count(make(k, T, R0, m, kind)) for k in ks}, flush=True)

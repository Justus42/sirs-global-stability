"""Reviewer's own floating point core for PR 278 (written from the model equations, not from the PR's code).

Rates are constant on age steps.  r = 1 - s - i is eliminated.  One linear system per step for
  s, i, 1        steady state with pressure J  (lam = J b)
  p, j           p = -ds, j = di: response to a relative pressure change e^{zt}
  int H i, int H j
usual SIRS:   s' = -lam s + w (1-s-i),  variant K:  s' = -lam s + w (1-s);   i' = lam s - g i
z is an eigenvalue iff char(z) = int H j / int H i - 1 = 0.
"""
import numpy as np
from scipy.linalg import expm


def _mats(z, d, lam, g, w, H, usual):
    n = len(d)
    M = np.zeros((n, 7, 7), complex)
    k = 1.0 if usual else 0.0
    M[:, 0, 0], M[:, 0, 1], M[:, 0, 2] = -lam - w, -k * w, w
    M[:, 1, 0], M[:, 1, 1] = lam, -g
    M[:, 3, 0], M[:, 3, 3], M[:, 3, 4] = lam, -(z + lam + w), k * w
    M[:, 4, 0], M[:, 4, 3], M[:, 4, 4] = lam, -lam, -(z + g)
    M[:, 5, 1] = M[:, 6, 4] = H
    return M


def arr(n, *xs):
    return [np.broadcast_to(np.asarray(x, float), (n,)) for x in xs]


def char(z, d, lam, g, w, H, usual=True):
    d = np.asarray(d, float)
    lam, g, w, H = arr(len(d), lam, g, w, H)
    y = np.zeros(7, complex)
    y[0] = y[2] = 1
    for E in expm(_mats(z, d, lam, g, w, H, usual) * d[:, None, None]):
        y = E @ y
    return y[6] / y[5] - 1


def newton(z, *a, usual=True, it=60):
    """Secant iteration; returns z or None.  A hit is accepted only if char is tiny there."""
    z0, z1 = z, z * (1 + 1e-4) + 1e-5
    f0, f1 = char(z0, *a, usual=usual), char(z1, *a, usual=usual)
    for _ in range(it):
        if f1 == f0:
            break
        z2 = z1 - f1 * (z1 - z0) / (f1 - f0)
        if not np.isfinite(z2) or abs(z2) > 1e3 or z2.real < -5:
            return None
        z0, f0, z1 = z1, f1, z2
        f1 = char(z1, *a, usual=usual)
        if abs(f1) < 1e-11:
            return z1
    return z1 if abs(f1) < 1e-8 else None


def count(*a, usual=True, top=None, n=1500):
    """Eigenvalues with Re z > 0 by the argument principle along the imaginary axis (float).
    Returns (number, max phase step); trust only if the step is well below pi."""
    g = np.max(a[2])
    top = top or 40 * np.sqrt(g) + 5 * g
    ys = np.concatenate([np.linspace(0, 1, n // 4, endpoint=False), np.geomspace(1, top, n)])
    v = np.array([char(1j * y, *a, usual=usual) for y in ys])
    st = np.angle(v[1:] / v[:-1])
    tot = st.sum() + np.angle(-1 / v[-1])
    return int(round(-tot / np.pi)), float(np.abs(st).max())


def r0(d, lam, g, w, H, usual=True):
    d = np.asarray(d, float)
    lam, g, w, H = arr(len(d), lam, g, w, H)
    def run(l0):                       # int H i / J in the limit J -> 0 (s = 1) or at J
        y = np.zeros(4); y[0] = y[2] = 1
        for k in range(len(d)):
            M = np.zeros((4, 4))
            if not l0:
                M[0, 0], M[0, 1], M[0, 2] = -lam[k] - w[k], -float(usual) * w[k], w[k]
            M[1, 0], M[1, 1], M[3, 1] = lam[k], -g[k], H[k]
            y = expm(M * d[k]) @ y
        return y[3]
    return run(True) / run(False)

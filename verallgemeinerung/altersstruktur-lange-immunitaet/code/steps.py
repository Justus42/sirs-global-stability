"""Age-structured SIRS with rates that are constant on age steps (floating point).

s' = -lam s + w r,  i' = lam s - g i,  r' = g i - w r,  lam = J b(a),  s(0) = 1.
H = h*pi (infectiousness times survival).  A steady state with pressure J exists after
scaling h so that int H i = J.  z is an eigenvalue of the linearisation iff char(z) = 0.
"""
import numpy as np
from scipy.linalg import expm
from scipy.optimize import root

# name: (step lengths [years], b, H, w, g, J)
EXAMPLES = {
    "M10": ([2, 2, 71], [4, 3, 1], [1, 4, 1], 1 / 10, 52, 3 / 100),
    "M5": ([1.5, 1.5, 72], [5, 3, 1], [1, 5, 1], 1 / 5, 52, 1 / 20),
    "M2": ([1, 1, 73], [15, 6, 1], [1, 15, 1], 1 / 2, 52, 1 / 25),
}


def example(name):
    d, b, H, w, g, J = EXAMPLES[name]
    n = len(d)
    return d, [J * x for x in b], [g] * n, [w] * n, H


def integrals(z, d, lam, g, w, H):
    """(int H i, int H j): steady state and its response (times J) to a pressure change e^{zt}."""
    lam, g, w, H = (np.asarray(x, float) for x in (lam, g, w, H))
    A = np.zeros((len(d), 8, 8), complex)
    A[:, 0, 0], A[:, 0, 2] = -lam, w                              # s
    A[:, 1, 0], A[:, 1, 1] = lam, -g                              # i
    A[:, 2, 1], A[:, 2, 2] = g, -w                                # r
    A[:, 3, 0], A[:, 3, 3], A[:, 3, 5] = lam, -lam - z, -w        # p = -ds
    A[:, 4, 0], A[:, 4, 3], A[:, 4, 4] = lam, -lam, -g - z        # j = di
    A[:, 5, 4], A[:, 5, 5] = g, -w - z                            # rho = dr
    A[:, 6, 1] = A[:, 7, 4] = H
    y = np.zeros(8, complex)
    y[0] = 1
    for E in expm(A * np.asarray(d, float)[:, None, None]):
        y = E @ y
    return y[6], y[7]


def char(z, *a):
    I, Y = integrals(z, *a)
    return Y / I - 1


def eigenvalue(z0, *a):
    def f(v):
        c = char(complex(*v), *a)
        return [c.real, c.imag]
    sol = root(f, [z0.real, z0.imag], tol=1e-12)
    return complex(*sol.x), sol.success


def r0(d, lam, g, w, H):
    """R0 after scaling h so that J is the steady state: int H i0 / int H i, i0' = lam - g i0."""
    y = np.zeros(7)
    y[0] = y[1] = 1
    for D, l, G, W, h in zip(d, lam, g, w, H):
        A = np.zeros((7, 7))
        A[1, 1], A[1, 3] = -l, W
        A[2, 1], A[2, 2] = l, -G
        A[3, 2], A[3, 3] = G, -W
        A[4, 0], A[4, 4] = l, -G
        A[5, 4] = A[6, 2] = h
        y = expm(A * D) @ y
    return y[5] / y[6]


def unstable_count(*a, top=400., n=3000):
    """Number of eigenvalues with positive real part (floating point, argument principle):
    winding number of char along the imaginary axis; char -> -1 for large |z|."""
    y = np.concatenate([np.linspace(0, 1, n // 5, endpoint=False), np.geomspace(1, top, n)])
    v = np.array([char(1j * q, *a) for q in y])
    step = np.angle(v[1:] / v[:-1])
    fine = np.max(np.abs(step)) < 1 and abs(v[-1] + 1) < .5
    return int(round(-2 * (np.sum(step) + np.angle(-1 / v[-1])) / (2 * np.pi))), bool(fine)

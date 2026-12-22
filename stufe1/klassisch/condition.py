"""Explicit weights and condition B for two cities, plus V' straight from its definition.

Nothing here uses the simplified formula for V' from the proof; the search in
search.py therefore also tests that formula.
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "numerik"))
from model import DISTRIBUTIONS, equilibrium, sample_parameters  # noqa: E402,F401


def coupling_ratios(W, g, d, x, y, z):
    """Q_i = x_i* z_i* W_ij y_j* / ((gamma_i + delta_i)(1 - z_i*) y_i*), j the other city."""
    out = np.array([W[0, 1], W[1, 0]])
    return x * z * out * y[::-1] / ((g + d) * (1 - z) * y)


def condition_B(Q):
    return Q[0] + Q[1] / 4 <= 1 and Q[1] + Q[0] / 4 <= 1


def weights(W, g, d, x, y, z):
    """c_i = W_ji y_i* (1 - z_j*), a = c/x*, b = c delta/(x* gamma); scaled to sum(c) = 1."""
    c = np.array([W[1, 0], W[0, 1]]) * y * (1 - z)[::-1]
    c = c / c.sum()
    return c / x, c * d / (x * g), c


def old_weights(W, g, d, x, y, z):
    """Weights from ZIEL.md, point 2: c_i x_i* W_ij y_j* balanced. Known to fail."""
    c = np.array([x[1] * W[1, 0] * y[0], x[0] * W[0, 1] * y[1]])
    c = c / c.sum()
    return c / x, c * d / (x * g), c


def vdot(p, e, w, Y, X, Z):
    """V' and the sum of the absolute values of its terms; rows of Y, X, Z are states.

    X is passed separately because 1 - y - z loses all digits when x is tiny.
    """
    W, g, d = (np.asarray(q, np.longdouble) for q in p)
    x, y, z = (np.asarray(q, np.longdouble) for q in e)
    a, b, c = (np.asarray(q, np.longdouble) for q in w)
    F = Y @ W.T
    dz = g * Y - d * Z
    terms = np.concatenate([
        a * (X - x) * d * Z, -a * (X - x) * X * F,
        b * (Z - z) * dz,
        c * X * F, -c * g * Y, -c * y * X * (F / Y), c * g * y + 0 * Y], axis=1)
    return terms.sum(1), abs(terms).sum(1)


def weights_work(Q, z, grid=400):
    """Sharp test for exactly these weights (numerical, on a grid): with p_i^2 = (1-z_i)/(1-z_i*)
    in [0, 1/(1-z_i*)] they work iff (p-q)^2 <= (1-p^2)^2/Q_0 + (1-q^2)^2/Q_1 throughout."""
    top = 1 / np.sqrt(1 - z)
    axis = [np.unique(np.concatenate([
        np.linspace(0, t, grid), 1 + (t - 1) * np.geomspace(1e-5, 1, grid // 2),
        1 - np.geomspace(1e-5, 1, grid // 2)])) for t in top]
    p, q = axis[0][:, None], axis[1][None]
    gap = (p - q) ** 2 - (1 - p ** 2) ** 2 / Q[0] - (1 - q ** 2) ** 2 / Q[1]
    return gap.max() <= 1e-15

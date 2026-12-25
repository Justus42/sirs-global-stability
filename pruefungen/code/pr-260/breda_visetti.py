"""R0 and number of endemic states in example (5.4) of Breda and Visetti, arXiv 0806.3424v2.

Endemic states are the solutions W > 0 of phi(W) = 1, see (4.11). Floating point only.
"""
import numpy as np

a = np.linspace(0, np.pi / 2, 60001)
K = ((a < np.pi / 6) | (a > np.pi / 3)).astype(float)
L = np.where(a < np.pi / 6, a, np.where(a < np.pi / 3, np.pi / 6, a - np.pi / 6))
surv, alpha, R0d = np.cos(a), 10.0, 27.0


def cumulative(f):
    return np.concatenate(([0.0], np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(a))))


def parts(W):
    J = np.exp(-alpha * a) * cumulative(K * np.exp(-W * L + alpha * a))
    H = cumulative(surv * J)[-1]
    F = cumulative(surv * (np.exp(-W * L) + W * J))[-1]
    return H, F  # G = F because r = 1


def phi(W):
    H, F = parts(W)
    return R0d * max(1 - F / H / 18, 0) * F


H0, F0 = parts(0.0)
print("R0 =", round(18 * (1 - 1 / R0d) * H0 / F0, 4))
grid = np.linspace(1e-3, 12, 600)
s = np.sign([phi(W) - 1 for W in grid])
print("phi(W) = 1 near W =", [round(float(grid[i]), 2) for i in np.flatnonzero(s[1:] != s[:-1])])

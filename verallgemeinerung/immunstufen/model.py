"""Network SIRS with m immunity stages: right-hand side, endemic equilibrium, Jacobian, function V (m = 2)."""
import numpy as np


def endemic(W, g, d):
    """Endemic equilibrium (x, y, z) by Newton's method from above; W: n x n, g: n, d: n x m."""
    k = 1 + g * (1 / d).sum(1)
    f = W.sum(1)
    for step in range(300):
        # Newton for h(f) = f - W f/(g + k f); h is convex, so the iteration from above decreases to the root
        slope = np.eye(len(g)) - W * (g / (g + k * f) ** 2)
        new = f - np.linalg.solve(slope, f - W @ (f / (g + k * f)))
        done = np.max(np.abs(new / f - 1)) < 1e-12
        f = new
        if done:
            break
    y = f / (g + k * f)
    return g * y / f, y, g[:, None] * y[:, None] / d


def field(W, g, d, x, y, z):
    f = W @ y
    flow = d * z
    dz = np.concatenate([(g * y)[:, None], flow[:, :-1]], axis=1) - flow
    return flow[:, -1] - x * f, x * f - g * y, dz


def jacobian(W, g, d):
    """Jacobian at the endemic equilibrium in the coordinates (y, z), x eliminated."""
    n, m = d.shape
    x, y, _ = endemic(W, g, d)
    f = W @ y
    J = np.zeros((n * (m + 1),) * 2)
    at = lambda k: slice(k * n, (k + 1) * n)          # block 0: y, block k: z_k
    J[at(0), at(0)] = x[:, None] * W - np.diag(f + g)
    for k in range(1, m + 1):
        J[at(0), at(k)] = -np.diag(f)
        J[at(k), at(k)] = -np.diag(d[:, k - 1])
        J[at(k), at(k - 1)] = np.diag(g if k == 1 else d[:, k - 2])
    return J


def weights(W, g, eq):
    """City weights c_i: c_i g_i y_i* is the stationary vector of w_ij = W_ij y_j*/f_i*."""
    x, y, _ = eq
    w = W * y / (W @ y)[:, None]
    n = len(g)
    A = np.vstack([w.T - np.eye(n), np.ones(n)])
    mu = np.linalg.lstsq(A, np.r_[np.zeros(n), 1], rcond=None)[0]
    return mu / (g * y)


def v_dot(W, g, d, eq, c, state):
    """dV/dt for the function V of SATZ.md, Theorem 2; also returns the sum of absolute terms."""
    X, Y, Z = eq
    x, y, z = state
    M = Z.sum(1)
    a = [M / (Y + M), np.ones_like(Y), Y * Z[:, 0] / M, Z[:, 0]]
    dx, dy, dz = field(W, g, d, x, y, z)
    terms = np.array([a[0] * (1 - X / x) * dx, a[1] * (1 - Y / y) * dy,
                      a[2] * (1 - Z[:, 0] / z[:, 0]) * dz[:, 0], a[3] * (1 - Z[:, 1] / z[:, 1]) * dz[:, 1]]) * c
    return terms.sum(), np.abs(terms).sum()

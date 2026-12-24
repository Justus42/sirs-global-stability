"""Two (or m) stages of immunity with births and deaths, any number of cities.

x' = mu (1 - x) + d_m z_m - x (W y),   y' = x (W y) - (g + mu) y,
z_1' = g y - (d_1 + mu) z_1,   z_k' = d_{k-1} z_{k-1} - (d_k + mu) z_k.
Arrays: g, mu of shape (n,), d of shape (m, n), a state s of shape (..., 2 + m, n) in the order x, y, z_1, ..., z_m.
"""
import numpy as np


def field(W, g, mu, d, s):
    x, y = s[..., 0, :], s[..., 1, :]
    m = d.shape[0]
    new = x * (y @ W.T)
    out = [mu * (1 - x) + d[-1] * s[..., 1 + m, :] - new, new - (g + mu) * y]
    inflow = g * y
    for k in range(m):
        z = s[..., 2 + k, :]
        out.append(inflow - (d[k] + mu) * z)
        inflow = d[k] * z
    return np.stack(out, axis=-2)


def threshold(W, g, mu):
    return np.abs(np.linalg.eigvals(W / (g + mu))).max()


def endemic(W, g, mu, d):
    """Endemic equilibrium: solve (1 - T y) (W y) = (g + mu) y by the monotone iteration, then Newton steps."""
    ratios, r = [np.ones_like(g), g / (d[0] + mu)], g + mu
    for k in range(1, d.shape[0]):
        ratios.append(ratios[-1] * d[k - 1] / (d[k] + mu))
    T = sum(ratios)
    y = 1 / T
    for _ in range(400):
        f = W @ y
        y = f / (r + T * f)
    for _ in range(50):
        f = W @ y
        res = (1 - T * y) * f - r * y
        jac = (1 - T * y)[:, None] * W - np.diag(T * f + r)
        y = y - np.linalg.solve(jac, res)
    return np.stack([1 - T * y] + [q * y for q in ratios])


def jacobian(W, g, mu, d, e):
    """Linearisation in the coordinates y, z_1, ..., z_m (x eliminated)."""
    m, n = d.shape
    x, f = e[0], W @ e[1]
    J = np.zeros(((m + 1) * n, (m + 1) * n))
    b = lambda i, j: (slice(i * n, (i + 1) * n), slice(j * n, (j + 1) * n))
    J[b(0, 0)] = x[:, None] * W - np.diag(f + g + mu)
    for k in range(m):
        J[b(0, k + 1)] -= np.diag(f)
        J[b(k + 1, k)] += np.diag(g if k == 0 else d[k - 1])
        J[b(k + 1, k + 1)] -= np.diag(d[k] + mu)
    return J


def random_network(rng, n, m=2, spread=1.5, births=True):
    """Random irreducible network with R0 > 1, all rates different; some cities closed (mu = 0), some with d_m = 0."""
    g = np.exp(rng.normal(0, spread, n))
    d = np.exp(rng.normal(-1, spread, (m, n)))
    mu = np.exp(rng.normal(-1.5, spread, n)) * (rng.random(n) < 0.85) if births else np.zeros(n)
    d[-1] *= (rng.random(n) < 0.85) | (mu == 0)
    W = np.exp(rng.normal(0, spread, (n, n))) * (rng.random((n, n)) < 0.5)
    for i in range(n):
        W[i, (i + 1) % n] += np.exp(rng.normal(0, spread))
    W *= (1 + np.exp(rng.normal(0, spread))) / threshold(W, g, mu)
    return W, g, mu, d


def balance(L):
    """c > 0 with equal row and column sums of c_i L_ij."""
    n = len(L)
    P = L / L.sum(1, keepdims=True)
    A = np.vstack([P.T - np.eye(n), np.ones(n)])
    m = np.linalg.lstsq(A, np.append(np.zeros(n), 1), rcond=None)[0]
    return m / L.sum(1)

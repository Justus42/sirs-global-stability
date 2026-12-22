"""Own implementation of the network model with vaccination (review of PR 56). Written from the model text only.

State per city: x, I_q (q in stages of the city), z0 = 1 - x - sum I.  All functions work on batches (rows = states).
"""
import numpy as np


class Net:
    def __init__(s, city, b, T, rho, W, mu, nu, de, p):
        s.city, s.b, s.T, s.rho, s.W = map(np.asarray, (city, b, T, rho, W))   # T[q, p]: rate q -> p
        s.mu, s.nu, s.de, s.p = map(np.asarray, (mu, nu, de, p))
        s.n, s.m = len(s.mu), len(s.city)
        s.S = np.eye(s.n)[s.city]                                              # stage x city indicator
        s.out = s.rho + s.mu[s.city] + s.T.sum(1)
        s.X = (s.mu * (1 - s.p) + s.de) / (s.mu + s.nu + s.de)                 # disease-free share
        s.M = np.diag(s.out) - s.T.T                                           # I' = b J - M I
        s.dur = np.linalg.solve(s.M, s.b)                                      # expected time in q per infection
        s.K = (s.W * s.dur) @ s.S * s.X[:, None]                               # K_ij
        s.R0 = np.abs(np.linalg.eigvals(s.K)).max()

    def rhs(s, x, I):
        z0 = 1 - x - I @ s.S
        J = x * (I @ s.W.T)
        return (s.mu * (1 - s.p - x) - s.nu * x + s.de * z0 - J,
                J[:, s.city] * s.b + I @ s.T - I * s.out)

    def scaled(s, R0):
        return Net(s.city, s.b, s.T, s.rho, s.W * R0 / s.R0, s.mu, s.nu, s.de, s.p)

    def equilibrium(s):
        """(x*, I*) by damped fixed point and Newton on J; None if it does not verify."""
        L = s.dur @ s.S
        t = (1 + s.de * L) / (s.mu + s.nu + s.de)                              # x = X - t J
        A = (s.W * s.dur) @ s.S                                                # force of infection f = A J
        J = s.X / t
        for _ in range(3000):
            f = A @ J
            J = s.X * f / (1 + t * f)
        for _ in range(30):
            f = A @ J
            J = J - np.linalg.solve(np.eye(s.n) + np.diag(t * f) - (s.X - t * J)[:, None] * A, J - (s.X - t * J) * f)
        x, I = s.X - t * J, s.dur * J[s.city]
        if (J <= 0).any() or (x <= 0).any():
            return None
        dx, dI = s.rhs(x[None], I[None])
        if np.abs(dx).max() > 1e-11 * (1 + s.nu.max()) or np.abs(dI / (I * s.out)).max() > 1e-9:
            return None
        return x, I

    def jacobian(s, x, I):
        n, m = s.n, s.m
        f = s.W @ I
        G = np.zeros((n + m, n + m))
        G[:n, :n] = -np.diag(s.mu + s.nu + s.de + f)
        G[:n, n:] = -s.de[:, None] * s.S.T - x[:, None] * s.W
        G[n:, :n] = s.b[:, None] * s.S * f
        G[n:, n:] = -s.M + (s.b[:, None] * (x[:, None] * s.W)[s.city])
        return G


def irreducible(K):
    n = len(K)
    if n == 1:
        return K[0, 0] > 0
    return (np.linalg.matrix_power(np.eye(n) + (K > 0), n) > 0).all()


def general(rng, one_rate, spread=1.5, fast=None, nmax=4, mmax=4):
    """Random network; one_rate: same direct recovery rate in all stages of a city.  fast: range of log10(nu/rho)."""
    while True:
        n = rng.integers(1, nmax + 1)
        k = rng.integers(1, mmax + 1, n)
        city = np.repeat(np.arange(n), k)
        m = len(city)
        ln = lambda *a: np.exp(rng.normal(0, spread, a))
        same = city[:, None] == city[None]
        T = ln(m, m) * same * (rng.random((m, m)) < .45) * (1 - np.eye(m))
        b = rng.random(m) * (rng.random(m) < .6)
        tot = np.bincount(city, b, n)
        if (tot == 0).any():
            continue
        b = b / tot[city]
        reach = b > 0
        for _ in range(m):
            reach = reach | ((T * reach[:, None]).sum(0) > 0)
        if not reach.all():
            continue
        mu = ln(n) * (rng.random(n) < .5)
        rho = ln(n)[city] if one_rate else ln(m) * (rng.random(m) < .7)
        r = np.array([rho[city == i].max() for i in range(n)])
        nu = ln(n) * (rng.random(n) < .9) if fast is None else r * 10**rng.uniform(*fast, n)
        if one_rate and rng.random() < .2:
            nu = np.where(rng.random(n) < .5, r, nu)                           # special case nu = rho
        W = ln(n, m) * (rng.random((n, m)) < .45)                              # many stages that do not infect
        try:
            N = Net(city, b, T, rho, W, mu, nu, ln(n), rng.random(n) * (rng.random() < .3))
        except np.linalg.LinAlgError:
            continue
        if np.linalg.cond(N.M) > 1e10 or not irreducible(N.K > 1e-14):
            continue
        return N


def sairs(al, ka, ga, mu, nu, de, WA, WI, p=None):
    n = len(al)
    city = np.r_[np.arange(n), np.arange(n)]
    T = np.zeros((2 * n, 2 * n))
    T[np.arange(n), n + np.arange(n)] = al
    return Net(city, np.r_[np.ones(n), np.zeros(n)], T, np.r_[ka, ga], np.c_[WA, WI], mu, nu, de, 0 * mu if p is None else p)


def states(rng, N, eq, k):
    """Admissible states (x, I, z0 >= 0, city sums 1): near the equilibrium, wide, and at the boundary."""
    x, I = eq
    z0 = np.maximum(1 - x - I @ N.S, 1e-12)
    e = np.r_[x, I, z0]
    c = np.r_[np.arange(N.n), N.city, np.arange(N.n)]
    kind = rng.integers(0, 4, k)
    Y = e * np.exp(rng.normal(size=(k, len(e))) * rng.choice([1e-3, 1e-2, .1, .5, 2], (k, 1)))
    far = kind == 1
    Y[far] = np.exp(rng.uniform(-1, 0, (far.sum(), len(e))) * rng.choice([1, 5, 30], (far.sum(), 1)))
    one = kind == 2                                                            # few coordinates moved
    Y[one] = e * np.exp(rng.normal(size=(one.sum(), len(e))) * 3 * (rng.random((one.sum(), len(e))) < .3))
    S = np.eye(N.n)[c]
    Y = Y / (Y @ S)[:, c]
    return Y[:, :N.n], Y[:, N.n:N.n + N.m]

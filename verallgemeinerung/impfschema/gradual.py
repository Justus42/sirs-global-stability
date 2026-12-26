"""Gradual loss with a remainder of susceptibility q from the start: sigma(a) = q + (1 - q) P(X < a), X Gamma(mean theta M, cv ct).
make(): equilibrium for given F M (M = mean interval), any Gamma spread cv of the interval, clock restarted by infection;
R0 follows from F. calendar_level(): same sigma and R0, booster dates every M days that infection does not move."""
import numpy as np
from scipy.optimize import brentq
from scipy.linalg import toeplitz
from schedule import City, survival


def sigma(a, q, th, ct, M):
    return q + (1 - q) * (1 - survival(a, th * M, ct))


def city(q, theta, ct, cv, M, R0=1., D=7., cells=1000):
    """theta in days"""
    c = City(R0, M, 1., infectious=D, h=M / cells, amax=max(4, 1 + 9 * cv) * M, shape=cv, leaky=True)
    c.P = (1 - q) * survival(c.mid, theta, ct)
    return c


def make(q, th, ct, cv, M, FM, D=7.):
    c = city(q, th * M, ct, cv, M, D=D)
    F = FM / M
    E, Q = c.Q(F)
    G = c.G(M)
    c.R0 = F / c.gamma + (G * E).sum() / (G * Q).sum()
    c.beta = c.R0 * c.gamma
    B = 1 / (c.R0 * (G * Q).sum() * c.h)
    y = F / c.beta
    return c, dict(M=M, F=F, B=B, y=y, doses=B - c.gamma * y)


def calendar_level(s, h, F, gamma, M):
    """(R0, doses per person-day) of the calendar schedule with force F; s = sigma on midpoints of [0, M]"""
    n = len(s)
    E = np.exp(-F * (np.cumsum(s) - s / 2) * h)
    g = E * s
    ge = np.append(1.5 * g[0] - .5 * g[1], (g[1:] + g[:-1]) / 2)
    L = np.tril(toeplitz(ge, np.zeros(n))) * F * h
    L[np.arange(n), np.arange(n)] *= .5
    U = np.linalg.solve(np.eye(n) - L, g)       # mean susceptibility at time a after the booster
    # short infection: time spent infected is subtracted through y = F / beta
    S = U.mean()
    R0 = (1 + F * S / gamma) / S
    y = F / (R0 * gamma)
    return R0, (1 - y) / M


def calendar_for(q, theta, ct, M, R0, gamma, n=500):
    h = M / n
    s = sigma((np.arange(n) + .5) * h, q, theta / M, ct, M)
    f = lambda F: calendar_level(s, h, F, gamma, M)[0] - R0
    if f(1e-9) > 0:
        return None
    grid = np.append(1e-9, np.geomspace(1e-6, .2, 40) / M * 365 / 7)
    j = next((i for i in range(len(grid) - 1) if f(grid[i + 1]) > 0), None)      # smallest root
    if j is None:
        return None
    F = brentq(f, grid[j], grid[j + 1])
    return F, F / (R0 * gamma), calendar_level(s, h, F, gamma, M)[1]


def at_interval(c, M):
    """equilibrium with mean interval M (np.inf: no vaccination) for given R0; None if infection dies out"""
    G = c.G(M) if np.isfinite(M) else np.ones(c.n)

    def f(F):
        A, S = c.Q(F)
        return F / c.gamma + (G * A).sum() / (G * S).sum() - c.R0
    if f(1e-9) > 0:
        return None
    F = brentq(f, 1e-9, c.beta)
    A, S = c.Q(F)
    B = 1 / (c.R0 * (G * S).sum() * c.h)
    return dict(M=M, F=F, B=B, y=F / c.beta, doses=B - c.gamma * F / c.beta if np.isfinite(M) else 0.)

"""Which rates and which R0 the theorems allow, read off SATZ.md, sections 1 and 5; and how rates are drawn."""
import numpy as np

from model import F


def draw(rng, side, spreads=(1, 2, 4, 7)):
    while True:
        L = rng.choice(spreads)
        al, ka, ga, de, nu, mu = np.exp(rng.uniform(-L, L, 6))
        if side == 'k>=g':
            ka, ga = max(ka, ga), min(ka, ga)
            if rng.random() < .1:
                ka = ga
            if rng.random() < .05:
                ga = 0.
        else:
            ka, ga = min(ka, ga), max(ka, ga)
            if rng.random() < .3:
                ka = 0.
        nu *= rng.random() < .85
        mu *= rng.random() < .5
        if ga + mu > 0:
            G = (ga + mu) * (al + ka + mu) / (al + ga + mu)
            if rng.random() < .1 and G > mu:
                nu = (G - mu) * (1 + rng.choice([0, 1e-6, -1e-6, .01, -.01]))
            return tuple(F(float(t)) for t in (al, ka, ga, de, nu, mu))


def rows(M):
    """list of (name, mu0, type1, mu1, largest G = sqrt(R0) or None, smallest G) that SATZ.md allows for these rates"""
    n, d, k, m, A = M.nu, M.de, M.ka, M.m, M.A
    out = []
    if n >= 1 and M.c1 <= 0:
        return [('nu >= 1, c1 <= 0', F(0), 'mu', F(0), None, F(1))]
    if k >= 1:
        if n < 1 and M.b2 <= 0:
            muh = d * (1 - n) / A
            out = [('kappa >= 1, small R0', muh, 'mu', muh, 2 / muh - 1, F(1)),
                   ('kappa >= 1, large R0', muh, '*', F(0), None, 2 / muh - 1)]
        return out
    w = F(float(n)**.5) * (1 - F(1, 10**14))               # slightly too small, so (N) is only claimed when it holds
    if n > 0 and n * ((m + k - 1)**2 / (1 + d) - (1 - k)) + k * M.e0 >= m * (1 - 2 * w):
        if n < 1 or n >= m + k:
            out = [('(a)', d / A, 'mu', d / A, 1 + 2 * n / d, F(1))]
        else:
            out = [('(b)', d / A, 'mu', d * (1 + d) * M.c1 / (A * M.e0**2), 1 + 2 * (m + k) / d, F(1)),
                   ('(a)', d / A, 'mu', d / A, 1 + 2 * n / d, F(1))]
    return out


def covered(M, par):
    """is this set (rates and R0) inside theorem 1, theorem 2 or, for kappa >= gamma, the rest"""
    if par[1] >= par[2]:
        return True
    G = float(M.R0)**.5
    return any((r[4] is None or G <= r[4]) and G >= r[5] for r in rows(M))

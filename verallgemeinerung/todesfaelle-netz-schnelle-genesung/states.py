"""Reachable states: start without infection, then piecewise constant random force of infection f >= 0."""
import numpy as np
from scipy.linalg import expm


def reachable(c, rng, chains, pieces=7):
    A, b, l = c['A'], c['b'], c['l']
    free = np.linalg.solve(A, -np.array([c['Lam'], 0, 0, 0]))
    out, st = [], np.tile(free, (chains, 1))
    rates = np.array([c['r'], c['rho'], c['ez'], c['mu'], 1 / l])
    s_min = np.full(chains, 1e300)
    for p in range(pieces):
        mode = rng.integers(0, 4, chains)
        f = np.where(mode == 0, 0, np.where(mode == 1, np.exp(rng.normal(0, .3, chains)), np.exp(rng.uniform(-8, 8, chains)))) / l
        T = np.exp(rng.uniform(-5, 2.5, chains)) / rng.choice(rates, chains)
        if p == 0:
            f = np.exp(rng.uniform(-3, 3, chains)) / l
        M = np.zeros((chains, 5, 5))
        M[:, :4, :4] = A
        M[:, :4, 0] += f[:, None] * b
        M[:, 0, 4] = c['Lam']
        G = expm(M * T[:, None, None])
        st = np.einsum('nij,nj->ni', G, np.hstack([st, np.ones((chains, 1))]))[:, :4]
        out.append(st)
    st = np.concatenate(out)
    ok = (st[:, 0] > 0) & (st[:, 1] > 1e-250) & np.isfinite(st).all(1)
    return st[ok]

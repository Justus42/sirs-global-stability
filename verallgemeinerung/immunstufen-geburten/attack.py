"""Search for an unstable endemic equilibrium, and simulation from random starts. Usage: python3 attack.py [seed]"""
import sys

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize

from model import endemic, field, jacobian, random_network, threshold


def growth(p, n, m):
    """Largest real part, relative to the slowest rate scale, for log-rates p."""
    p = np.clip(p, -9, 9)
    W = np.exp(p[: n * n]).reshape(n, n)
    g, mu = np.exp(p[n * n: n * n + n]), np.exp(p[n * n + n: n * n + 2 * n])
    d = np.exp(p[n * n + 2 * n: -1]).reshape(m, n)
    W *= (1 + np.exp(p[-1])) / threshold(W, g, mu)
    try:
        e = endemic(W, g, mu, d)
        if not (np.isfinite(e).all() and e.min() > 0):
            return -1.0
        lam = np.linalg.eigvals(jacobian(W, g, mu, d, e))
    except np.linalg.LinAlgError:
        return -1.0
    k = lam.real.argmax()
    return lam[k].real / (abs(lam[k]) + 1e-12)          # > 0 means unstable, close to 0 only for oscillation


def search(rng, n, m, starts, evals):
    best, found = -1.0, 0
    for _ in range(starts):
        size = n * n + (2 + m) * n + 1
        p = rng.normal(0, 2, size)
        p[n * n: n * n + n] += 2                         # long immunity compared with the infection
        p[n * n + n: n * n + 2 * n] -= 3                 # slow births, the interesting case
        r = minimize(lambda q: -growth(q, n, m), p, method="Powell", options=dict(maxfev=evals, xtol=1e-3, ftol=1e-6))
        best, found = max(best, -r.fun), found + (-r.fun > 1e-6)
    print(f"stages {m}, cities {n}: unstable in {found} of {starts} searches, largest Re/|lambda| {best:+.4f}")


def simulate(rng, networks):
    worst = 0.0
    for _ in range(networks):
        W, g, mu, d = random_network(rng, int(rng.integers(1, 5)), spread=1.0)
        e = endemic(W, g, mu, d)
        lam = np.linalg.eigvals(jacobian(W, g, mu, d, e)).real.max()
        s = np.exp(rng.normal(0, 2, e.shape))
        s[1] *= 1e-3
        s /= s.sum(0)
        T = min(40 / -lam, 1e5)
        sol = solve_ivp(lambda t, q: field(W, g, mu, d, q.reshape(e.shape)).ravel(), (0, T), s.ravel(), method="LSODA",
                        rtol=1e-9, atol=1e-13)
        worst = max(worst, np.abs(sol.y[:, -1] - e.ravel()).max())
    print(f"simulation: {networks} networks, largest distance from the equilibrium at the end {worst:.1e}")


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = np.random.default_rng(seed)
    print("control, three stages (must find instability):")
    search(rng, 1, 3, 12, 1500)
    search(rng, 2, 3, 4, 3000)
    print("two stages:")
    for n, starts, evals in ((1, 30, 1500), (2, 12, 3000), (3, 6, 4000)):
        search(rng, n, 2, starts, evals)
    simulate(rng, 60)

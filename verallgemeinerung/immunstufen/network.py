"""Networks: dV/dt <= 0 for two stages, search for unstable equilibria for two stages, control with more stages.

Usage: python3 network.py v | search <cities> <stages> | ring
"""
import sys

import numpy as np
from scipy.optimize import minimize

from model import endemic, jacobian, v_dot, weights


def random_network(rng, n, m, spread=1.5):
    W = np.exp(rng.normal(0, 2, (n, n))) * (rng.random((n, n)) < 0.6)
    for i in range(n):                                  # a ring keeps the network irreducible
        W[i, (i + 1) % n] += np.exp(rng.normal(0, 1))
    g, d = np.exp(rng.normal(0, spread, n)), np.exp(rng.normal(-1, spread, (n, m)))
    r0 = max(abs(np.linalg.eigvals(W / g)))
    return W * (1 + np.exp(rng.normal(0, 1.5))) / r0, g, d


def check_v(rng, networks, states):
    bad, worst = 0, -np.inf
    for _ in range(networks):
        n = rng.integers(1, 7)
        W, g, d = random_network(rng, n, 2)
        eq = endemic(W, g, d)
        c = weights(W, g, eq)
        ref = np.column_stack([eq[0], eq[1], eq[2]])
        for _ in range(states):
            q = ref * np.exp(rng.normal(0, rng.choice([0.1, 1, 3]), ref.shape))
            q /= q.sum(1, keepdims=True)
            val, size = v_dot(W, g, d, eq, c, (q[:, 0], q[:, 1], q[:, 2:]))
            worst = max(worst, val / size)
            bad += val > 1e-10 * size
    return bad, worst


def search(rng, n, m, starts, iters):
    """Maximise (largest real part)/(modulus of that eigenvalue) over all rates and couplings."""
    def value(p):
        p = np.clip(p, -14, 14)
        W = np.exp(p[:n * n]).reshape(n, n)
        g, d = np.exp(p[n * n:n * n + n]), np.exp(p[n * n + n:]).reshape(n, m)
        r0 = max(abs(np.linalg.eigvals(W / g)))
        if r0 < 1.001:
            W = W * 1.001 / r0
        e = np.linalg.eigvals(jacobian(W, g, d))
        e = e[abs(e) > 1e-9 * abs(e).max()]
        return -(e.real / abs(e)).max()
    best = -np.inf
    for _ in range(starts):
        p0 = np.concatenate([rng.normal(3, 2, n * n), rng.normal(3, 1, n), rng.normal(-1, 1, n * m)])
        r = minimize(value, p0, method="Nelder-Mead", options=dict(maxiter=iters, adaptive=True))
        best = max(best, -r.fun)
    return best


def ring(gamma, r0, cities, share):
    """Identical cities on a directed ring, three stages of rate 1; `share` of the contacts goes to the next city."""
    F = gamma * (r0 - 1) / (1 + 3 * gamma)
    J = np.diag([-F - gamma, -1, -1, -1]) + np.diag([0.0, 1, 1], -1)
    J[0, 1:] = -F
    J[1, 0] = gamma
    out = []
    for j in range(cities):                             # Fourier modes of the ring
        A = J.astype(complex)
        A[0, 0] += gamma * (1 - share + share * np.exp(2j * np.pi * j / cities))
        out.append(np.linalg.eigvals(A).real.max())
    return out[0], max(out)


if __name__ == "__main__":
    rng = np.random.default_rng(7)
    if sys.argv[1] == "v":
        print("two stages, dV/dt: %d violations in 400 networks x 200 states, largest dV/dt / size %.2e"
              % check_v(rng, 400, 200))
    elif sys.argv[1] == "search":
        n, m = int(sys.argv[2]), int(sys.argv[3])
        print(f"{n} cities, {m} stages: largest Re/|eigenvalue| found {search(rng, n, m, 4, 600):.2e}")
    else:
        best = max((ring(1000, r0, 200, share)[1], r0, share) for share in np.logspace(-5, 0, 60)
                   for r0 in np.linspace(1.004, 1.03, 53) if ring(1000, r0, 1, 0)[0] < 0)
        print("ring of 200 cities, gamma=1000, stages of rate 1: isolated city stable, ring unstable with "
              "growth rate %.3e at R0=%.4f, share=%.2e" % best)

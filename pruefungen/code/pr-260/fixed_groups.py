"""Endemic states of SIRS with fixed groups (no ageing), for the review of PR 260.

At equilibrium y = lam / (a + b lam) with lam = W y, a = g + mu, b = 1 + g / (d + mu)
(g recovery, d loss of immunity, mu births = deaths inside each group, W contacts).
Floating point only: an illustration, not a proof.
"""
import numpy as np


def endemic_states(W, g, d, mu=0.0, starts=200, seed=1):
    a, b = g + mu, 1 + g / (d + mu)
    rng = np.random.default_rng(seed)
    n, found = len(g), []
    for _ in range(starts):
        # Some groups start at exactly zero, so that states with uninfected groups are seen.
        y = rng.random(n) * 10.0 ** rng.uniform(-6, 0, n) * (rng.random(n) < 0.7) / b
        for _ in range(50000):
            lam = W @ y
            new = 0.5 * y + 0.5 * lam / (a + b * lam)  # damping removes 2-cycles
            done = np.abs(new - y).max() < 1e-14
            y = new
            if done:
                break
        assert np.abs(W @ y / (a + b * (W @ y)) - y).max() < 1e-12
        if y.max() > 1e-8 and all(np.abs(y - z).max() > 1e-6 for z in found):
            found.append(y)
    return sorted(tuple(float(v) for v in np.round(y, 5)) for y in found)


one = np.ones(3)
# Contact pattern of Franceschetti et al. 2012, Example 1: only (1,3), (2,2), (3,1).
W = np.array([[0, 0, 4.0], [0, 3.0, 0], [2.0, 0, 0]])
print("disconnected contacts:", endemic_states(W, one, 0.5 * one))
print("connected (+0.01):", endemic_states(W + 0.01, one, 0.5 * one))
print("connected, births/deaths, no waning:", endemic_states(W + 0.01, one, 0 * one, mu=0.02))
rng, several = np.random.default_rng(0), 0
for k in range(60):
    n = int(rng.integers(2, 6))
    W = rng.random((n, n)) * 10 ** rng.uniform(-2, 1, (n, n))
    g, d = 10 ** rng.uniform(-1, 1, n), 10 ** rng.uniform(-2, 1, n)
    several += len(endemic_states(W, g, d, mu=0.01, starts=10, seed=k)) > 1
print("random connected cases with more than one endemic state:", several, "of 60")

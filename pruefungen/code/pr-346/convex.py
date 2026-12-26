"""Theorem 3, float check: random convex P (mixtures of (1-t/a)^+ and exponentials), P(0)=1, equal pulses at equal distance: Psi > 0."""
import numpy as np
rng = np.random.default_rng(5); worst = 9
for _ in range(400):
    m = rng.integers(1, 5); p = rng.dirichlet(np.ones(m)); a = np.exp(rng.normal(0, 1.5, m)); kind = rng.random(m) < .5
    P = lambda t: sum(pi * (np.maximum(1 - t / ai, 0) if kd else np.exp(-t / ai)) for pi, ai, kd in zip(p, a, kind))
    tau = np.exp(rng.normal(0, 1)); t = (np.arange(4000) + .5) / 4000 * tau; J = np.arange(int(40 * a.max() / tau) + 2) * tau
    s0 = P(J).sum(); eta = rng.uniform(.02, .999) / s0; S = 1 - eta * sum(P(t + x) for x in J); b = 1 - eta * s0
    worst = min(worst, np.log(np.log1p(eta / b) / eta) + np.log(S).mean())
print("smallest Psi in 400 random cases: %.3e" % worst)

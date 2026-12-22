"""Largest real part of the eigenvalues at the endemic equilibrium of random networks (1 to 4 cities, births allowed).
Slope numbers e_ij are drawn in [-r, r] / (1 - y_j*), half of them at the ends.  Model A (SIRS) or B (SEIRS).
r = 1 is condition (C2) of SATZ.md.  r = 1.3 is the control.  Hint; for A there is a proof."""
import numpy as np
rng = np.random.default_rng(1)
for model in "AB":
    for r in (1., 1.3):
        pos = 0; best = -9; M = 40000
        for _ in range(M):
            n = int(rng.integers(1, 5)); w = 10 ** rng.uniform(-3, 3, (4, n)); al, ga, de = w[:3]; mu = rng.choice([0, 1]) * w[3]
            d = de + mu; k = al / (ga + mu) if model == "B" else 0 * al     # y* = k a* in model B
            r1 = (al if model == "B" else ga) + mu
            ky = k if model == "B" else np.ones(n); T = (1 if model == "B" else 0) + ky + ga * ky / d
            J = 10 ** rng.uniform(-3, 0, n) * .999 / T * r1; I1 = J / r1; y = ky * I1; x = 1 - T * I1
            sh = np.where(rng.random((n, n)) < .5, rng.random((n, n)), 0); sh[np.arange(n), (np.arange(n) + 1) % n] += .1; sh /= sh.sum(1, keepdims=True)
            q = np.where(rng.random((n, n)) < .5, rng.choice([-1, 1], (n, n)), rng.uniform(-1, 1, (n, n))) * r / (1 - y)
            K = J[:, None] * sh * q / y; Fo = np.diag(J / x); D = np.diag; O = np.zeros((n, n))
            if model == "A": A = np.block([[K - Fo - D(r1), -Fo], [D(ga), -D(d)]])
            else: A = np.block([[-Fo - D(r1), K - Fo, -Fo], [D(al), -D(ga + mu), O], [O, D(ga), -D(d)]])
            v = np.linalg.eigvals(A).real.max() / np.abs(A).max(); pos += v > 1e-10; best = max(best, v)
        print(f"model {model}, slopes up to {r}/(1-y*): unstable in {pos} of {M}, largest real part / largest entry {best:.1e}", flush=True)

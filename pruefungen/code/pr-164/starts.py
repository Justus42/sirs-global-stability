"""Numerical check of `Fades` and `Attracts` (own code): random networks in which stage I infects only from some cities."""
import numpy as np
from scipy.integrate import solve_ivp
rng = np.random.default_rng(164)
worst = [0.0, 0.0]; count = [0, 0]; spread = 0.0
while min(count) < 60:
    n = rng.integers(1, 5)
    bA = rng.uniform(0, 2, (n, n)) + 0.05
    bI = rng.uniform(0, 4, (n, n)) * (rng.random(n) < 0.5)      # some columns are zero
    al, dA, dI, g, nu, mu = (rng.uniform(lo, hi, n) for lo, hi in
        [(.3, 1), (0, .5), (.2, 1), (.1, .6), (0, .3), (.05, .2)])
    k, d = al + dA + mu, dI + mu
    S0 = (g + mu) / (g + mu + nu)
    K = S0[:, None] * (bA / k + bI * al / (k * d))
    if max(abs(np.linalg.eigvals(K))) < 1.2: continue
    def f(t, v):
        S, A, I, R = v.reshape(4, n); F = bA @ A + bI @ I
        return np.concatenate([mu - F*S - (mu+nu)*S + g*R, F*S - k*A, al*A - d*I, dA*A + dI*I + nu*S - (g+mu)*R])
    ends = []
    for case in (0, 1, 1):
        w = rng.dirichlet(np.ones(4), n).T
        if case == 0:                                            # nobody can infect others
            w[0] += w[1]; w[1] = 0
            bad = bI.any(0); w[0] += w[2] * bad; w[2] *= ~bad
        elif bI.any():                                           # only stage I, only where it infects
            bad = bI.any(0); w[0] += w[1]; w[1] = 0; w[3] += w[2] * ~bad; w[2] *= bad
        s = solve_ivp(f, (0, 400), w.ravel(), rtol=1e-9, atol=1e-12, method="LSODA").y[:, -1]
        if case == 0:
            worst[0] = max(worst[0], abs(s - np.concatenate([S0, 0*S0, 0*S0, 1 - S0])).max()); count[0] += 1
        else:
            ends.append(s); worst[1] = max(worst[1], abs(f(0, s)).max()); assert s[n:3*n].min() > 1e-4; count[1] += 1
    spread = max(spread, abs(ends[0] - ends[1]).max())
print("starts without infectious people:", count[0], "distance to the state without infection:", worst[0])
print("starts with infectious people:", count[1], "size of the right-hand side at the end:", worst[1],
      "distance between two ends:", spread)

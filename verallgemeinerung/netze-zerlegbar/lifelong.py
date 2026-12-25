"""Some cities with lifelong immunity (delta = 0, no births). Prediction: there the infection dies out, and the other cities
behave as if those cities were deleted, except that a first spark may have come through them."""
import numpy as np
from limits import network, predict, reach, simulate
rng = np.random.default_rng(5); worst = wy = 0; runs = 0; through = longer = 0
for _ in range(60):
    W, g, d = network(rng); n = len(g); D = rng.random(n) < .3
    if D.all() or not D.any(): continue
    K = np.flatnonzero(~D); d1 = np.where(D, 0., d); WK = W[np.ix_(K, K)]
    for _ in range(3):
        B = rng.choice(n, 1 + n // 4, replace=False); q = rng.dirichlet([1] * 3, n)
        y0 = np.zeros(n); y0[B] = q[B, 1] * 10 ** rng.uniform(-6, 0); z0 = np.minimum(q[:, 2], .9 * (1 - y0))
        A = reach(W, B); BK = [i for i, k in enumerate(K) if k in A]
        e = predict(WK, g[K], d[K], BK)[0]; m = len(K); T0 = 3e2 / min(d[K].min(), g.min(), 1)
        for T in (T0, 10 * T0, 100 * T0):
            u = simulate(W, g, d1, y0, z0, T)
            if max(abs(u[K] - e[:m]).max(), abs(u[n + K] - e[m:]).max(), u[:n][D].max()) < 1e-6: break
        longer += T > T0
        worst = max(worst, abs(u[K] - e[:m]).max(), abs(u[n + K] - e[m:]).max()); wy = max(wy, u[:n][D].max()); runs += 1
        through += abs(e - predict(WK, g[K], d[K], [i for i, k in enumerate(K) if k in B])[0]).max() > 1e-6
print(f"{runs} runs: largest distance to the prediction in cities with waning immunity {worst:.1e}, largest y left in cities without {wy:.1e}; {longer} runs needed more than the usual time")
print(f"runs in which the spark had to come through other cities: {through}")

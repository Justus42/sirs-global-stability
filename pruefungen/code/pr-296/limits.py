"""Search for a counterexample to points 1 and 4 (last sentence): simulated limit against e^T with T = T(B)."""
import sys, numpy as np
from sirs import *
N, seed, crit = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); rng = np.random.default_rng(seed)
worst = 0; runs = bad = slow = mixed = tiny = 0; ctrl = {'all self-sustaining parts, whatever B': 0, 'only parts that contain a city of B': 0, 'T without the cities downstream': 0}
for _ in range(N):
    W, g, d, lab = network(rng, critical=crit); n = len(g)
    for _ in range(4):
        B, y0, z0 = start(rng, n); T = support(W, g, B, lab); y, z = equilibrium(W, g, d, T); t = 200 / min(g.min(), d.min())
        dist = lambda s: max(abs(s[0] - y).max(), abs(s[1] - z).max())
        for k in (1, 30, 900):
            D = dist(run(W, g, d, y0, z0, [k * t])[0])
            if D < 1e-6: break
        else:                                  # still not there: accept only if it keeps shrinking (critical parts)
            E = dist(run(W, g, d, y0, z0, [900 * t * 100])[0]); slow += 1; bad += not (crit and E < .75 * D); D = 0 if crit and E < .75 * D else D
        runs += 1; worst = max(worst, D); mixed += 0 < T.sum() < n; tiny += y0.max() < 1e-3
        for r, U in (('all self-sustaining parts, whatever B', support(W, g, range(n), lab)),
                     ('only parts that contain a city of B', support(W, g, B, [(C, b and bool(set(C) & set(B))) for C, b in lab])),
                     ('T without the cities downstream', np.isin(np.arange(n), [i for C, b in lab if b and T[C[0]] for i in C]))):
            ctrl[r] += (U != T).any()
print(f"{N} networks, {runs} runs ({mixed} with 0 < |T| < n, {tiny} started with all y < 1e-3): largest distance {worst:.1e}; not at the predicted limit: {bad}; shrinking but not yet there: {slow - bad}")
for r, c in ctrl.items(): print(f"  control, wrong rule '{r}': predicts another set in {c} runs")

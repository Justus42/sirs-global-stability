"""Reviewer check of pull request 436 (floating point, a hint): the admissible band [l(q), u(q)] of Theorem B.
For random (theta, k, mu) and each q the curve a = e^q b^k, w >= 0 is scanned; l = max of zeros at lower points, u = min at upper points.
Checked: l < u for q != 0, the band meets [0, 1/eta], its distance d(q) from 1 tends to 0 with q, and beta = 1 is strict on q = 0."""
import numpy as np
from scipy.optimize import brentq
np.seterr(all='ignore'); rng = np.random.default_rng(436)
def band(q, th, k, mu, n):
    et = 1 - th; e = (k - 1) * et
    w = lambda lb: 1 - mu * (th * np.exp(q + k * lb) + et * np.exp(lb) - 1 + e * np.expm1(lb))
    hi = 1.; 
    while w(hi) > 0: hi *= 2
    lo = -1.
    while w(lo) < 0: lo *= 2
    top = brentq(w, lo, hi, xtol=1e-15); grid = top - np.r_[0, np.logspace(-9, 2.3, n)]
    grid = grid[(np.abs(k * grid) < 600) & (np.abs((k - 1) * grid) < 600)]                 # avoid overflow of t = b/a
    def zeros(lb):
        la = q + k * lb; W = np.maximum(w(lb), 0); X = th * np.exp(la) + et * np.exp(lb); t = np.exp(lb - la)
        sl = th + et * t - W / np.exp(lb); return -(W - t - np.log(X)) / sl, sl
    for _ in range(3):                                                        # refine around the two extrema
        z, sl = zeros(grid); assert np.isfinite(z[sl != 0]).all(); L = np.where(sl < 0, z, -np.inf); U = np.where(sl > 0, z, np.inf); i, j = L.argmax(), U.argmin()
        new = [np.linspace(grid[max(m - 1, 0)], grid[min(m + 1, len(grid) - 1)], n // 4) for m in (i, j)]
        grid = np.unique(np.concatenate([grid, *new]))[::-1]
    return L[i], U[j]
def scan(name, runs, sigma, n=3000):
    bad = miss = 0; gap = np.inf; dist = {1e-1: 0, 1e-2: 0, 1e-3: 0}; total = 0
    for _ in range(runs):
        s, th, mu = sigma(), rng.choice([rng.random(), 10**rng.uniform(-3, 0)]), 10**rng.uniform(-2, 2)
        for q in [*(rng.normal(0, 1, 6) * 10**rng.uniform(-2, 1, 6)), *(sg * m for m in dist for sg in (1, -1))]:
            l, u = band(q, th, 1 / s, mu, n); total += 1; bad += not l < u; miss += not (l < 1 / (1 - th) and u > 0)
            if np.isfinite(l + u): gap = min(gap, (u - l) / (abs(l) + abs(u)))
            if abs(q) in dist: dist[abs(q)] = max(dist[abs(q)], l - 1, 1 - u)
    print(f"{name}: {total} curves, l >= u: {bad}, band misses [0,1/eta]: {miss}, smallest relative gap {gap:.1e}")
    print('   largest d(q) for |q| =', {m: float(f'{v:.3g}') for m, v in dist.items()})
scan('sigma in (0,1)', 500, lambda: rng.uniform(.02, .98)); scan('control sigma in (1,20), l >= u must occur', 300, lambda: 1 + 19 * rng.random())
# q = 0, beta = 1
worst = -np.inf
for _ in range(2000):
    s, th, mu = rng.uniform(.02, .98), rng.random(), 10**rng.uniform(-2, 2); et = 1 - th; k = 1 / s
    b = np.exp(rng.choice([-1, 1], 2000) * 10**rng.uniform(-3, .7, 2000)); a = b**k; X = th * a + et * b
    w = 1 - mu * (X - 1 + (k - 1) * et * (b - 1)); g = (w >= 0) & (a > 1e-200); v = w * (1 - 1 / b) - b / a * (1 - X / b) - np.log(X)
    worst = max(worst, (v / (b - 1)**2)[g].max())
print(f'q = 0: largest phi(1)/(b-1)^2 = {worst:.2e} (must be < 0)')

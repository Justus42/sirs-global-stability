"""How far does B0 reach? Largest q such that W_ij e^(q s_ij), gamma_i e^(q t_i) satisfies B0, for
rank-one systems with equal gamma and random directions s, t in [-1, 1]. Floating point, a hint."""
import numpy as np

from search import DIST, draw, setup


def b0(W, g, d):
    x, y, z, p = setup(W, g, d)
    b, P, k = W / p, p * x, d * (g + d) / g
    M = np.abs(b[:, 0] - b[:, 1]).max()
    kappa = min((W @ y / 2).min(), (k / (4 * P)).min())
    return 18 * M < kappa and (24 * M * P[:, None] < b).all()


rng = np.random.default_rng(1)
for dist in DIST:
    out = []
    for _ in range(100):
        W, g, d = draw(rng, dist, "rank one, equal gamma")
        s, t = rng.uniform(-1, 1, (2, 2)), rng.uniform(-1, 1, 2)
        lo, hi = -8., 0.
        for _ in range(25):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if b0(W * np.exp(10 ** mid * s), g * np.exp(10 ** mid * t), d) else (lo, mid)
        out.append(10 ** lo)
    print(dist, "10 %%, median, 90 %%: %.2g %.2g %.2g" % tuple(np.percentile(out, (10, 50, 90))))

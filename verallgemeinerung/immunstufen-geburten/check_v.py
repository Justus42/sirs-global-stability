"""V' computed directly from the differential equations on random networks. Usage: python3 check_v.py [networks] [states] [seed]"""
import sys

import numpy as np

from model import balance, endemic, field, random_network


def weights(e, g, mu, d, kind):
    x, y, z1, z2 = e
    M, N, r = z1 + z2, 1 - x, g + mu
    if kind == "satz":
        return np.stack([r * M / (g * N), np.ones_like(x), r * d[1] * z1 * z2 / (g**2 * M), r * d[1] * z2 / (g * d[0])])
    return np.stack([M / N, np.ones_like(x), y * z1 / M, z1])        # weights of the theorem without births


def states(rng, e, size):
    n = e.shape[1]
    out = []
    for spread in (0.05, 0.5, 2.0, 5.0):
        w = e * np.exp(rng.normal(0, spread, (size // 5,) + e.shape))
        out.append(w)
    out.append(np.exp(rng.normal(0, 3, (size - len(out) * (size // 5),) + e.shape)))
    # the same direction in all cities, and x or y close to zero
    s = np.concatenate(out)
    s[::7, 1] *= 1e-6
    s[::11, 0] *= 1e-6
    return s / s.sum(1, keepdims=True)


def run(networks, size, seed, kind, births=True):
    rng = np.random.default_rng(seed)
    bad, worst, used, err = 0, -np.inf, 0, 0.0
    for _ in range(networks):
        W, g, mu, d = random_network(rng, int(rng.integers(1, 7)), births=births)
        e = endemic(W, g, mu, d)
        assert (e >= 0).all() and e[:3].min() > 0
        err = max(err, np.abs(field(W, g, mu, d, e)).max() / (g + mu).max())
        c = balance(e[0][:, None] * W * e[1])
        assert (c > 0).all()
        s = states(rng, e, size)
        a = c * weights(e, g, mu, d, kind)
        f = field(W, g, mu, d, s)
        terms = a * (1 - np.where(e > 0, e, 0) / s) * f
        dV, scale = terms.sum((1, 2)), np.abs(terms).sum((1, 2)) + 1e-300
        ratio = dV / scale
        used += len(s)
        bad += ratio.max() > 1e-9
        worst = max(worst, ratio.max())
    print(f"{kind:6s} births={births}: networks with V' > 0: {bad} of {networks}, states {used}, "
          f"largest V'/(sum of |terms|) {worst:.2e}, equilibrium error {err:.1e}")


if __name__ == "__main__":
    a = [int(v) for v in sys.argv[1:]] + [1500, 4000, 1][len(sys.argv) - 1:]
    run(a[0], a[1], a[2], "satz")
    run(a[0] // 3, a[1], a[2] + 1, "satz", births=False)
    print("control, weights of the theorem without births (must fail):")
    run(a[0] // 3, a[1], a[2] + 2, "old")

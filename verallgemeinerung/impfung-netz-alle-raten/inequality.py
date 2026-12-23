"""F >= 0 of SATZ.md for one city with kappa <= gamma, all rates, random states (floating point), with controls.

Usage: inequality.py SEED
"""
import sys
import numpy as np

np.seterr(all="ignore")


def h1(d):
    """h(1 + d) = d - ln(1 + d), accurate for small d"""
    return np.where(np.abs(d) < 1e-3, d * d * (1 / 2 - d / 3 + d * d / 4 - d**3 / 5), d - np.log1p(np.maximum(d, -1 + 1e-300)))


def F(rates, s, Q, T, change=None):
    ga, ka, r, de, nu, P = rates
    H, R = (nu + de) / (1 + de), 1 + P
    l = 1 / (H * P)
    n, p = nu * l, P / R
    zs, q, u = (1 + n) / de, de * Q, s - 1
    N, D = 1 - l * u - Q, n * u - q
    v = N / (1 + T / r)
    neg = np.where((nu <= 1) & (q > -1), (1 + n) / (l * R), 1.0) * Q / (zs + Q)
    pos = np.where(nu <= 1, H * p * q / (1 + q), Q / (zs + Q))
    if change == "g = 0 for Q > 0":
        pos = 0 * Q
    if change == "half of g for Q > 0":
        pos = pos / 2
    g = np.where(Q < 0, neg, pos)
    zdot = N - 1 + D - (1 - ka) * v * T / r
    t, eps = ga / r * T, 1 / (2 + l + zs)
    res = np.where(t >= -1 + eps, h1(np.maximum(t, -1 + eps)), h1(-1 + eps) - (1 - eps) / eps * (t + 1 - eps))
    if change == "no L":
        res = 0 * res
    if change == "old L, theta = min(1, gamma/r)":
        res = h1(np.minimum(1, ga / r) * T)
    parts = [h1(-u / s), u / s * D, -g * zdot, res]
    return sum(parts), sum(np.abs(x) for x in parts), N


def run(L, seed, change=None, M=2_000_000):
    rng = np.random.default_rng(seed)
    ga = 1 + np.exp(rng.uniform(-L, L, M))
    ka = np.where(rng.random(M) < 0.3, 0, np.where(rng.random(M) < 0.5, rng.random(M), 1 - np.exp(-rng.uniform(0, L, M))))
    r = (ga - ka) / (ga - 1)                       # Gamma = 1
    de, nu = np.exp(rng.uniform(-L, L, (2, M)))
    nu = np.where(rng.random(M) < 0.1, 0, nu)
    P = np.exp(rng.uniform(-2 * L, L, M))
    l = (1 + de) / ((nu + de) * P)
    zs, R, Qm = (1 + nu * l) / de, 1 + P, 1 + l
    k, x = rng.integers(0, 4, M), rng.random(M)
    Q = np.where(rng.random(M) < 0.4, -zs * np.where(k % 2 == 0, x, np.exp(-12 * x)),
                 np.select([k == 0, k == 1, k == 2], [Qm * x, np.exp(-12 * x), np.exp(-2 * L * x) / de], Qm * np.exp(-20 * x)))
    top = np.minimum(R, 1 + (1 - Q) / l)
    k, x = rng.integers(0, 5, M), rng.random(M)
    s = np.select([k == 0, k == 1, k == 2, k == 3],
                  [x * top, top * np.exp(-12 * x), 1 - np.exp(-14 * x), 1 + (top - 1) * np.exp(-14 * x)], top * (1 - np.exp(-14 * x)))
    T = np.where(rng.random(M) < 0.6, -np.where(rng.random(M) < 0.5, rng.random(M), np.exp(-14 * rng.random(M))), np.exp(rng.uniform(-14, 14, M)))
    f, scale, N = F((ga, ka, r, de, nu, P), s, Q, T, change)
    good = (s > 0) & (s <= top) & (N > 0) & (Q > -zs) & np.isfinite(f) & (scale > 1e-26)
    q = np.where(good, f / np.where(good, scale, 1), 1)
    return good.sum(), (q < -1e-10).sum(), q.min()


seed = int(sys.argv[1])
for L in (1.5, 4, 8):
    out = [run(L, 10 * seed + j) for j in range(2)]
    print(f"rates up to e^{L}: states {sum(o[0] for o in out)}  violated {sum(o[1] for o in out)}  min F/scale {min(o[2] for o in out):.1e}")
print("controls (violations expected):")
for c in ("g = 0 for Q > 0", "half of g for Q > 0", "no L", "old L, theta = min(1, gamma/r)"):
    o = run(6, 10 * seed + 7, c)
    print(f"  {c:32s} violated {o[1]} of {o[0]}")

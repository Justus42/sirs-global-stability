"""Claims of the surrounding text.  Section 11: with this g, is (1) really false once (d) is clearly violated?  Section 1: shares of
covered cities.  Table rows of [N] against (d)."""
import numpy as np

import unit

rng = np.random.default_rng(7)


def cities(n, factor, fast):
    """(d) violated by exactly this factor in delta"""
    al, P = np.exp(rng.uniform(-3, 3, (2, n)))
    ka = rng.random(n) * (rng.random(n) > .3)
    G = (al + ka) / (al + 1)
    nu = G * (1 + rng.exponential(2, n)) if fast else G * np.exp(-rng.exponential(2, n))
    top = G * np.minimum(al + ka, 1) / (1 - ka)
    if fast:
        top = np.minimum(top, G)
    return unit.constants(al, ka, np.ones(n), top * factor, nu, P)


def city_min(c, i, m=120000):
    d = {k: np.full(1, v[i]) for k, v in c.items()}
    k = rng.integers(0, 3, m)
    t = rng.random(m)
    Q = np.where(k == 0, t, np.where(k == 1, 1 - 1e-6 - np.exp(-9 * t) * .999, np.exp(-9 * t)))
    smax = np.minimum(d["R"], 1 + (1 - Q) / d["l"])
    w = np.exp(rng.uniform(-12, 0, m))
    s = np.where(rng.random(m) < .5, 1 + (smax - 1) * w, np.minimum(1, smax) * (1 - w * .999))
    T = np.where(rng.random(m) < .3, np.exp(rng.uniform(-9, 9, m)), -np.minimum(1 - 1e-9, np.where(rng.random(m) < .5, rng.random(m), np.exp(-9 * rng.random(m)))))
    *f, N = unit.parts(d, s, Q, T)
    q = sum(f) / sum(np.abs(x) for x in f)
    return np.where((N > 0) & (s > 0) & (s <= d["R"]), q, 9).min()


for fast in (False, True):
    for factor in (1, 1.5, 3, 20, 1000):
        c = cities(120, factor, fast)
        q = np.array([city_min(c, i) for i in range(120)])
        print(f"nu {'>' if fast else '<='} Gamma, delta = {factor:6g} x bound of (d): F < 0 found in {np.sum(q < -1e-9):3d} of 120 cities")

for L in (1.5, 3, 5):
    n = 1_000_000
    al, ga, de, nu = np.exp(rng.uniform(-L, L, (4, n)))
    ka = ga * rng.random(n)
    G = (al + ka) * ga / (al + ga)
    d = (de * (ga - ka) <= G * np.minimum(al + ka, ga)) & ((nu <= G) | (de <= G))
    old = (nu <= ka) | ((ka <= nu) & (ka + de <= al + ga) & ((5 * de <= 6 * nu) | ((de <= 2 * nu) & (50 * de <= al + ga))))
    lo = de <= G
    print(f"kappa < gamma, rates e^-{L}..e^{L}: old {old.mean():.3f}, (d) {d.mean():.3f}, together {(d | old).mean():.3f}; "
          f"immunity longer than infection: old {old[lo].mean():.3f}, together {(d | old)[lo].mean():.3f}")
al, ga = np.exp(rng.uniform(-3, 3, (2, 1000000)))
ka = ga * np.exp(rng.exponential(1, 1000000)) * (1 + 1e-9)
print("kappa > gamma: a* <= theta in", int(np.sum(ga / (al + ga) <= np.minimum(1, ga / (al + ka)))), "of 1000000 cities (text: never), kappa <= Gamma in", int(np.sum(ka <= (al + ka) * ga / (al + ga))))

# Section 11 again: alpha = gamma = 1, kappa = mu = 0, nu = 1/4, delta = 10, x* = 1/2 violates (d) by a factor 20, yet F >= 0 (hand argument in the report)
one = np.ones(120)
c = unit.constants(one, 0 * one, one, 10 * one, one / 4, one)
print(f"city alpha=gamma=1, kappa=0, nu=1/4, delta=10, x*=1/2: factor over (d) {c['de'][0] * (c['ga'][0] - 1) / min(1, c['ga'][0] / c['r'][0]):.3g}, "
      f"smallest F/size in {120 * 120000} states {min(city_min(c, i) for i in range(120)):.2e}")
# the same argument in general, nu <= Gamma:  phi = delta (gamma - 1)/theta <= min((1 + delta) sqrt(R/P), P A + nu (1 + delta))
n = 400000
c = unit.constants(*np.exp(rng.uniform(-4, 4, (1, n))), rng.random(n) * (rng.random(n) > .3), np.ones(n), np.exp(rng.uniform(-3, 9, n)), np.exp(-rng.exponential(2, n)), np.exp(rng.uniform(-4, 4, n)))
phi = c["de"] * (c["ga"] - 1) / np.minimum(1, c["ga"] / c["r"])
sel = np.flatnonzero((c["nu"] <= 1) & (phi > 1) & (phi <= np.minimum((1 + c["de"]) * np.sqrt(c["R"] / c["P"]), c["P"] * (c["nu"] + c["de"]) + c["nu"] * (1 + c["de"]))))[:200]
q = np.array([city_min(c, i) for i in sel])
print(f"weaker condition for nu <= Gamma: {len(sel)} cities that violate (d) (median factor {np.median(phi[sel]):.3g}), F < 0 found in {np.sum(q < -1e-9)}")

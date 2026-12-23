"""Random test of F >= 0 over rates and states, with controls. Run: python3 inequality.py [extended]"""
import numpy as np
import sys
from city import city, admissible, extended, F, slope

rng = np.random.default_rng(1)


def rates_e(n, L):
    """kappa <= gamma, nu <= Gamma, (d) violated; Lambda spread evenly up to e^L times the bound of (d)"""
    al, ga, P = (np.exp(rng.uniform(-L, L, n)) for _ in range(3))
    ka = ga * rng.random(n) ** rng.choice([1, 4], n) * (rng.random(n) > .25)
    G = (al + ka) * ga / (al + ga)
    de = G * np.minimum(al + ka, ga) / np.maximum(ga - ka, 1e-12) * np.exp(rng.uniform(0, L, n))
    nu = G * np.exp(-rng.exponential(L / 2, n)) * (rng.random(n) > .05)
    return city(al, ka, ga, de, nu, P)


def rates(n, L, fast):
    al, de, P = (np.exp(rng.uniform(-L, L, n)) for _ in range(3))
    ga = np.exp(rng.uniform(-L, L, n))
    ka = ga * np.where(rng.random(n) < .25, 0, rng.random(n) ** rng.choice([1, 4], n))
    G = (al + ka) * ga / (al + ga)
    nu = G * (np.exp(rng.exponential(L / 2, n)) if fast else np.exp(-rng.exponential(L / 2, n)))
    nu = np.where((rng.random(n) < .05) & (not fast), 0, nu)
    # half of the cities close to the boundary of the hypothesis
    r = al + ka
    top = G * np.minimum(r, ga) / np.maximum(ga - ka, 1e-12)
    if fast:
        top = np.minimum(top, G)
    de = np.where(rng.random(n) < .5, np.minimum(top, np.exp(L) * G) * (1 - 1e-9), de)
    return city(al, ka, ga, de, nu, P)


def states(c, n):
    """states with 0 < s <= R, N >= 0, z > 0, concentrated near all the corners"""
    def unit(n):
        x = rng.random(n)
        k = rng.integers(0, 4, n)
        t = np.exp(-rng.exponential(4, n))
        return np.where(k == 0, t, np.where(k == 1, 1 - t, x))
    Qneg = -c["zs"] * unit(n)
    small = -np.minimum(c["zs"], 1 / c["de"]) * unit(n)
    kind = rng.integers(0, 4, n)
    Q = np.where(kind == 0, Qneg, np.where(kind == 1, small, unit(n)))
    smax = np.minimum(c["R"], 1 + (1 - Q) / c["l"])
    s = np.where(rng.random(n) < .5, 1 + (smax - 1) * unit(n), smax * unit(n))
    near = rng.random(n) < .2
    s = np.where(near, np.minimum(smax, 1 + rng.normal(size=n) * .1 * np.exp(-rng.exponential(2, n))), s)
    share = np.where(rng.random(n) < .5, unit(n), np.clip(c["as_"] * np.exp(rng.normal(size=n) * np.exp(-rng.exponential(2, n))), 0, 1 - 1e-12))
    return s, Q, np.clip(share, 1e-14, 1 - 1e-14)


def run(name, L, fast, select=None, g=None, n=2_000_000, reps=4):
    tested = bad = 0
    worst = np.inf
    where = None
    for _ in range(reps):
        c = rates_e(n, L) if fast is None else rates(n, L, fast)
        ok = admissible(c, 1 + 1e-6) if select is None else select(c)
        s, Q, sh = states(c, n)
        val, sc, N = F(c, s, Q, sh, None if g is None else g(c, Q))
        ok &= (s > 1e-12) & (s <= c["R"]) & (N >= 0) & (c["zs"] + Q > 0) & np.isfinite(val)
        q = np.where(ok, val / sc, np.inf)
        tested += ok.sum()
        bad += (q < -1e-9).sum()
        i = np.argmin(q)
        if q[i] < worst:
            worst, where = q[i], (Q[i], s[i], sh[i])
    print(f"{name:66s} states {tested:9d}  violated {bad:7d}  min F/scale {worst: .2e}  at Q={where[0]:.3g} s={where[1]:.3g}")


def run_extended():
    """section 8a: cities that violate (d)"""
    for L in (1.5, 4, 8):
        run(f"(e) holds, (d) violated, rates up to e^{L}", L, None, select=lambda c: extended(c) & ~admissible(c))
    print("controls (violations expected):")
    run("first part of (e) weakened by a factor 4", 4, None, select=lambda c: extended(c, 100, 1e9) & ~extended(c, 4, 1e9))
    run("second part of (e) weakened by a factor 4", 4, None, select=lambda c: extended(c, 1, 1e9) & ~extended(c, 1, 4))


if __name__ == "__main__" and "extended" in sys.argv:
    run_extended()
elif __name__ == "__main__":
    for L in (1.5, 4, 8):
        run(f"nu <= Gamma, rates up to e^{L}", L, False)
        run(f"nu >= Gamma, rates up to e^{L}", L, True)
    print("controls (violations expected):")
    run("U = 0", 4, False, g=lambda c, Q: 0 * Q)
    run("half the slope", 4, False, g=lambda c, Q: slope(c, Q) / 2)
    run("double the slope", 4, False, g=lambda c, Q: 2 * slope(c, Q))
    run("(d) violated by a factor 20 or more, kappa <= gamma", 4, False,
        select=lambda c: (c["ka"] <= c["ga"]) & ~admissible(c, 20))

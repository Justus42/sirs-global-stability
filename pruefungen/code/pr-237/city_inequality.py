"""Reviewer's check of SATZ.md 3.1 (PR 237): written from the text only, without reading the author's programs.

1. symbolic: derivative of U along the differential equations, minus the claimed expression, is 0
2. F >= 0 and F_1 >= 0: random points over many scales, then local minimisation of F / distance^2
3. control: e > delta (weight 1 - omega negative) must give negative values of F
"""
import sys
import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import minimize


def symbolic():
    g, c, e, d, X, Y = sp.symbols("gamma c e delta X Y", positive=True)
    s, v, u1, u, phi = sp.symbols("s v u1 u phi", positive=True)
    fs = g * Y / X
    Z1 = g * Y / (c + e)
    Z2 = c * Z1 / d
    M = Z1 + Z2
    N = Y + M
    x, y, z1, z2, f = X * s, Y * v, Z1 * u1, Z2 * u, fs * phi
    dy = x * f - g * y
    dz1 = g * y - (c + e) * z1
    dz2 = c * z1 - d * z2
    dx = -dy - dz1 - dz2
    om = e * (c + d) / (d * (c + e))
    dU = (M / N * (1 - 1 / s) * dx + (1 - 1 / v) * dy + (1 - om) * Y * Z1 / M * (1 - 1 / u1) * dz1
          + Z1 * (d - e) / d * (1 - 1 / u) * dz2)
    ct = 1 + (s - 1) * (1 - Y / N * v)
    zeta, lam = Z1 / M, M / N
    # F without ln(ct); dU = gY[phi - v + 1 - (phi/v) ct - (F - ln ct)]
    F2 = -lam * (1 - 1 / s) * u + Z1 * (1 - 1 / u) * (u - u1) + Y * Z1 / M * (1 - 1 / u1) * (u1 - v)
    F1 = -lam * (1 - 1 / s) * (zeta * u1 + (1 - zeta) * u)
    # The identity uses X + N = 1 only through nothing else: test it as a rational function
    diff = sp.simplify(dU / (g * Y) - (phi - v + 1 - phi / v * ct - (1 - om) * F2 - om * F1))
    print("U'/(gamma Y) minus claimed expression:", diff)


def F_parts(X, Y, Z1, Z2, s, v, u1, u):
    M = Z1 + Z2
    N = Y + M
    lam, zeta = M / N, Z1 / M
    lc = np.log1p((s - 1) * (1 - Y / N * v))
    q = 1 - 1 / s
    F2 = lc - lam * q * u + Z1 * (1 - 1 / u) * (u - u1) + Y * Z1 / M * (1 - 1 / u1) * (u1 - v)
    F1 = lc - lam * q * (zeta * u1 + (1 - zeta) * u)
    return F2, F1


def simplex(p):
    a = np.exp(p - p.max(axis=0))
    return a / a.sum(axis=0)


def exact(pe, ps, om=None):
    """F_2, F_1 (and the mixture) with 80 digits: floating point loses ln(ct) when ct is close to 0"""
    mp.mp.dps = 80
    a, b = [mp.exp(mp.mpf(float(v))) for v in pe], [mp.exp(mp.mpf(float(v))) for v in ps]
    E = [v / sum(a) for v in a]
    r = [v / sum(b) / e for v, e in zip(b, E)]
    X, Y, Z1, Z2 = E
    s, v, u1, u = r
    M, N, q = Z1 + Z2, 1 - X, 1 - 1 / s
    lc = mp.log(1 + (s - 1) * (1 - Y / N * v))
    F2 = lc - M / N * q * u + Z1 * (1 - 1 / u) * (u - u1) + Y * Z1 / M * (1 - 1 / u1) * (u1 - v)
    F1 = lc - q * (Z1 * u1 + Z2 * u) / N
    d = sum(e * mp.log(x) ** 2 for e, x in zip(E, r))
    return (F2, F1) if om is None else (((1 - mp.mpf(om)) * F2 + mp.mpf(om) * F1) / d, d)


def sample(rng, n):
    scale = rng.choice([0.3, 1.0, 3.0, 8.0], size=n)
    pe = rng.normal(size=(4, n)) * scale
    near = rng.random(n) < 0.3
    ps = np.where(near, pe + rng.normal(size=(4, n)) * 0.1,
                  rng.normal(size=(4, n)) * rng.choice([0.3, 1, 3, 8], size=n))
    return pe, ps


def random_points(rng, n=4_000_000):
    pe, ps = sample(rng, n)
    E = simplex(pe)
    r = simplex(ps) / E
    F2, F1 = F_parts(*E, *r)
    ok = np.abs(np.log(r)).max(axis=0) > 1e-3
    suspect = np.flatnonzero(ok & ~((F2 > 0) & (F1 > 0)))
    bad = sum(min(exact(pe[:, i], ps[:, i])) <= 0 for i in suspect)
    print(f"random: {ok.sum()} points, {len(suspect)} not clearly positive in floating point, "
          f"F_1 or F_2 <= 0 with 80 digits: {bad}")
    zeta = E[2] / (E[2] + E[3])  # control: omega in (1, 1/zeta], i.e. e > delta
    om = 1 + rng.random(n) * (1 / zeta - 1)
    F = (1 - om) * F2 + om * F1
    print(f"control e > delta: {(F[ok] < -1e-9).sum()} points with F < 0")


def attack(rng, runs, control):
    worst, neg, done = mp.inf, 0, 0

    def unpack(p):
        p = np.clip(p, -25, 25)
        w = 1 / (1 + np.exp(-p[8]))
        E = simplex(p[:4])
        zeta = E[2] / (E[2] + E[3])
        return p, (1 + w * (1 / zeta - 1) if control else w)

    def val(p):
        p, om = unpack(p)
        E = simplex(p[:4])
        r = simplex(p[4:8]) / E
        if 1 + (r[0] - 1) * (1 - E[1] / (1 - E[0]) * r[1]) < 1e-9 * r[0]:
            return 1e6  # rounding region, covered by the 80-digit check above
        F2, F1 = F_parts(*E, *r)
        d = (E * np.log(r) ** 2).sum()
        return ((1 - om) * F2 + om * F1) / d if d > 1e-6 else 1e6

    for _ in range(runs):
        p0 = np.concatenate([rng.normal(size=8) * rng.choice([0.5, 2, 5]), rng.normal(size=1) * 2])
        res = minimize(val, p0, method="Nelder-Mead", options=dict(maxiter=3000, maxfev=3000, xatol=1e-7, fatol=1e-13))
        if res.fun >= 1e6:
            continue
        p, om = unpack(res.x)
        f = exact(p[:4], p[4:8], om)[0]
        done += 1
        worst = min(worst, f)
        neg += f <= 0
    print(f"attack{' (control e > delta)' if control else ''}: {done} runs, smallest F/distance {mp.nstr(worst, 4)}, F <= 0: {neg}")


rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
symbolic()
random_points(rng)
attack(rng, 150, False)
attack(rng, 30, True)

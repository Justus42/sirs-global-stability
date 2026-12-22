"""Attack on the whole function V = V0 + (1-q) S0 + q S1, for q = 0, 1 and in between.  Usage: attack.py SEED SECONDS

V' comes from the four model equations.  Floating point only proposes candidates; their sign is then decided in fractions.
S0 is found with a Riccati solver, rounded to fractions, and its strict matrix inequality is checked exactly.
"""
import sys
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.linalg import solve_continuous_are

rng = np.random.default_rng(int(sys.argv[1]))


def draw():
    while True:
        p = np.exp(rng.uniform(-1, 1, 6) * rng.choice([1, 2, 4]))       # alpha kappa gamma delta mu nu
        p[[1, 2, 4, 5]] *= rng.random(4) > .25                            # rates that may vanish
        if rng.random() < .4:
            p[3] *= np.exp(-rng.uniform(0, 7))
        if rng.random() < .15:
            p[5] = .9999 * (p[0] + p[1] + p[2] + p[4])                    # nu close to its bound
        p = [Fr(float(f'{c:.6g}')) for c in p]
        al, ka, ga, de, mu, nu = p
        if ga + mu > 0 and nu < al + ka + ga + mu:
            return p


def const(p):
    al, ka, ga, de, mu, nu = p
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    return A, r, g, (r + de + de * al / g) / A, 1 + (al + ka - nu) / g


def lmi(P, p):
    """Matrix of d/dt(z'Pz)/2 + (u-a) a in (u, y, a); must be negative definite.  P = (k, p, n)."""
    al, de = p[0], p[3]
    A, r, g, _, _ = const(p)
    k, m, n = P
    c = A - r - de
    return [[-2 * A * k, -de * k - (A + g) * m, k * c + m * al + 1],
            [0, -2 * (de * m + g * n), m * c + n * al], [0, 0, Fr(-2)]]


def negdef(M):
    (a, b, c), (_, d, f), (_, _, h) = M
    return a < 0 and a * d - b * b > 0 and a * (d * h - f * f) - b * (b * h - f * c) + c * (b * f - d * c) < 0


def S0(p):
    """S0 = (r/x*) * (k u^2 + 2 m u y + n y^2)/2, any strict solution."""
    al, de = float(p[0]), float(p[3])
    A, r, g, _, _ = map(float, const(p))
    M = np.array([[-A, -de], [0, -g]])
    b = np.array([[A - r - de], [al]])
    # want P > 0 with M'P + PM + eps + (P b + c)(P b + c)'/(2 - eps) = 0,  c = (1, 0)
    for eps in 10. ** -np.arange(1, 12):
        R = 2 - eps
        try:
            X = solve_continuous_are(M, b, eps * np.diag([1, 1]), -R * np.eye(1), s=np.array([[1.], [0.]]))
        except Exception:
            continue
        P = [Fr(float(X[0, 0])), Fr(float(X[0, 1])), Fr(float(X[1, 1]))]
        if negdef(lmi(P, p)):
            return P
    return None


def setup(p, R0):
    al, ka, ga, de, mu, nu = p
    A, r, g, T, G = const(p)
    X0 = (mu + de) / A
    x = X0 / R0
    a = (X0 - x) / T
    k = r / ((T + G) * A * x)
    m = k * (r + de - A) / al
    n = k / g * (A * (T * G + 1) * g * g / al ** 2 - de * (r + de - A) / al)
    return (x, a, al * a / g), (k, m, n)


def vdot(p, q, eq, F1, F0, s, e, v):
    al, ka, ga, de, mu, nu = p
    x, a, y = eq
    r = al + ka + mu
    S, I1, I2 = x * s, a * e, y * v
    R = 1 - S - I1 - I2
    inf = r * a * s * ((1 - q) * e + q * v)
    dS, da, dy = mu - inf - (mu + nu) * S + de * R, inf - r * I1, al * I1 - (ga + mu) * I2
    k, m, n = [(1 - q) * r / x * c0 + q * c1 for c0, c1 in zip(F0, F1)]
    u, z = S + I1 - x - a, I2 - y
    t = [(1 - 1 / e) * da, q * r / al * (1 - 1 / v) * dy, (k * u + m * z) * (dS + da), (m * u + n * z) * dy]
    return t


def worst(p, q, R0, F0):
    """Largest V' found by hill climbing, then its exact sign."""
    eq, F1 = setup(p, R0)
    fp, fq, fe, f1, f0 = ([float(c) for c in z] if not isinstance(z, Fr) else float(z) for z in (p, q, eq, F1, F0))
    E = np.array(fe)

    def rel(Z):
        t = np.array(vdot(fp, fq, fe, f1, f0, *Z.T))
        return t.sum(0) / (np.abs(t).sum(0) + 1e-300)

    def ok(Z):
        return (Z @ E <= 1) & (np.abs(Z - 1).max(1) > 1e-3)
    n = 2500
    Z = np.vstack([np.exp(rng.normal(size=(n, 3)) * rng.choice([.01, .1, 1, 3], size=(n, 1))),
                   np.exp(rng.uniform(np.log(1e-9), 0, (n, 3))) / E, rng.dirichlet([.4] * 4, n)[:, :3] / E])
    Z[::17, 0] = 0
    Z = Z[ok(Z) & (Z[:, 1:] > 0).all(1)]
    b = Z[np.argsort(-rel(Z))[:80]]
    for _ in range(25):
        c = b * np.exp(rng.normal(size=b.shape) * rng.choice([.003, .03, .3], size=(len(b), 1)))
        c = np.where(ok(c)[:, None], c, b)
        b = np.where((rel(c) > rel(b))[:, None], c, b)
    rb = rel(b)
    top = b[np.argmax(rb)]
    return sum(vdot(p, q, eq, F1, F0, *map(Fr, map(float, top)))) >= 0, rb.max()


if __name__ == '__main__':
    end, res = time.time() + float(sys.argv[2]), {}
    sets = none = edge = 0
    while time.time() < end:
        p = draw()
        F0 = S0(p)
        if F0 is None:
            none += 1
            continue
        sets += 1
        _, _, _, T, G = const(p)
        d = T / (T + G)
        on = rng.random() < .5
        edge += on
        f = Fr(1) if on else Fr(float(10 ** rng.uniform(-4, 0)))
        for q in (Fr(0), Fr(1), Fr(float(rng.random()))):
            res.setdefault('theorem, q = ' + (str(q) if q in (0, 1) else 'random'), []).append(worst(p, q, 1 + f * d, F0))
        res.setdefault('control, q = 1, R0-1 twenty times the limit', []).append(worst(p, Fr(1), 1 + 20 * d, F0))
    print(f'rate sets {sets}, exactly on the limit {edge}, S0 verified exactly in all of them; no rounded S0 found: {none}')
    for k, z in res.items():
        print(f"{k}: V' >= 0 (exact) in {sum(bool(a) for a, _ in z)} of {len(z)}, largest relative value {max(b for _, b in z):.1e}")

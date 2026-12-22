"""Search for V' >= 0, straight from the four model equations.  Floats only find candidates, every sign reported is exact.

Rates and states are turned into fractions and V'/B is a rational function of them, so the final sign has no rounding.
States go down to 1e-9 and include x = 0, x = X0 and the neighbourhood of the infection-free state.
Controls: rates outside (B), and states with x > X0.  Usage: python3 attack.py SEED SECONDS
"""
import sys
import time
from fractions import Fraction as Q

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))


def TG(al, ka, ga, de, mu, nu):
    A, g = mu + nu + de, ga + mu
    return (al + ka + mu + de + de * al / g) / A, 1 + (al + ka - nu) / g


def in_B(p):
    T, G = TG(*p)
    return p[5] <= p[0] + p[1] and T <= G <= T + 2 and (T - 2) ** 2 + (G - 2) ** 2 < 4


def draw(inside):
    """rates as fractions; kappa, gamma, mu, nu are zero with positive probability, nu = alpha + kappa sometimes"""
    while True:
        p = [Q(float(z)).limit_denominator(10 ** 4) for z in np.exp(rng.uniform(-2, 2, 6))]
        for i, prob in ((1, .25), (2, .15), (4, .4), (5, .2)):
            if rng.random() < prob:
                p[i] = Q(0)
        if rng.random() < .1:
            p[5] = p[0] + p[1]
        if p[0] > 0 and p[3] > 0 and p[2] + p[4] > 0 and in_B(p) == inside:
            return p


def vdot(p, X, q, s, e, v):
    """V'/B at (x, a, y) = (s x*, e a*, v y*); works for floats, arrays and fractions"""
    al, ka, ga, de, mu, nu = p
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    T, G = TG(*p)
    a = ((mu + de) / A - X) / T
    y = al * a / g
    B = r * a
    h = (T + G) / 2 - 1
    M = (T * G + 1) / 2 - h
    k = B / (2 * A * X * a)
    pp = k * (r + de - A) / al
    n = k / g * (2 * A * M * g * g / (al * al) - de * (r + de - A) / al)
    S, I1, I2 = s * X, e * a, v * y
    J = ((1 - q) * r / X * I1 + q * r * g / (al * X) * I2) * S
    dS = mu - J - (mu + nu) * S + de * (1 - S - I1 - I2)
    dA, dI = J - r * I1, al * I1 - g * I2
    u, z = S - X + I1 - a, I2 - y
    return ((1 - 1 / e) * dA + q * B / (al * a) * (1 - 1 / v) * dI + (k * u + pp * z) * (dS + dA)
            + (pp * u + n * z) * dI) / B


def attack(p, above):
    """largest value found over states with x <= X0 (or x > X0 if above), and its exact sign"""
    f = [float(z) for z in p]
    X0 = (p[3] + p[4]) / (p[3] + p[4] + p[5])
    lam = 10 ** rng.uniform(-4, 0)
    X = X0 * Q(float(lam if rng.random() < .5 else 1 - lam * .999)).limit_denominator(10 ** 6)
    q = [Q(0), Q(1), Q(int(rng.integers(1, 100)), 100)][rng.integers(3)]
    T, _ = TG(*p)
    a = (X0 - X) / T
    eq = np.array([float(X), float(a), float(a * p[0] / (p[2] + p[4]))])
    N = 3000
    st = np.vstack([np.exp(rng.normal(size=(N, 3)) * rng.choice([.01, .1, 1, 3], size=(N, 1))) * eq,
                    np.exp(rng.uniform(np.log(1e-9), 0, (N, 3)))])
    st[::7, 0] = float(X0) * (1 - 1e-9)
    st[1::50, 0] = 0
    if above:
        st[:, 0] = float(X0) + (1 - float(X0)) * rng.random(2 * N)

    def ok(z):
        side = z[:, 0] > float(X0) if above else z[:, 0] <= float(X0) * (1 - 1e-12)
        return side & (z.sum(1) <= 1) & (z[:, 1:].min(1) > 1e-10) & (np.abs(z / eq - 1).max(1) > 1e-4)

    def val(z):
        d = np.abs(z / eq - 1)
        return vdot(f, float(X), float(q), *(z / eq).T) / (d.max(1) ** 2 + 1e-300)
    st = st[ok(st)]
    if not len(st):
        return None
    b = st[np.argsort(-val(st))[:60]]
    for _ in range(25):
        c = b * np.exp(rng.normal(size=b.shape) * rng.choice([.003, .03, .3], size=(len(b), 1)))
        c = np.where((ok(c) & (val(c) > val(b)))[:, None], c, b)
        b = c
    worst = -np.inf
    for z in b[np.argsort(-val(b))[:3]]:
        S, I1, I2 = (Q(float(c)) for c in z)
        exact = vdot(p, X, q, S / X, I1 / a, I2 / (a * p[0] / (p[2] + p[4])))
        worst = max(worst, 1 if exact >= 0 else -1)
    return worst


if __name__ == '__main__':
    end = time.time() + float(sys.argv[2])
    kinds = {'theorem': (True, False), 'control, rates outside (B)': (False, False), 'control, x > X0': (True, True)}
    res = {k: [] for k in kinds}
    while time.time() < end:
        for k, (inside, above) in kinds.items():
            out = attack(draw(inside), above)
            if out is not None:
                res[k].append(out)
    for k, z in res.items():
        print(f"{k}: V' >= 0 (exact sign) for {sum(o > 0 for o in z)} of {len(z)} rate sets")

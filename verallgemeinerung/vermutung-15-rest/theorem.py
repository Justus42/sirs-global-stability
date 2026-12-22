"""Checks the theorem in SATZ.md on the original model (births mu, vaccination nu), one city.

V = G(a) + (beta_I x* y*/(alpha a*)) G(y) + S(x+a-x*-a*, y-y*) with the explicit quadratic form S of SATZ.md.
T, G and the condition (B): 1 <= T <= G <= T+2 and (T-2)^2 + (G-2)^2 < 4.  Usage: python3 theorem.py SEED SECONDS
"""
import sys
import time

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))


def draw(L):
    al, ka, ga, de, mu, nu = np.exp(rng.uniform(-L, L, 6))
    return al, ka, ga, de, mu * rng.integers(2), nu * (rng.random() < .8)


def TG(rates):
    al, ka, ga, de, mu, nu = rates
    A, g = mu + nu + de, ga + mu
    return (al + ka + mu + de + de * al / g) / A, 1 + (al + ka - nu) / g


def covered(rates):
    T, G = TG(rates)
    return 1 <= T <= G <= T + 2 and (T - 2) ** 2 + (G - 2) ** 2 < 4


def setup(rates, xs):
    """equilibrium for infection scale xs = x*/X0 = 1/R0 and weights k, p, n of S = k/2 U^2 + p U Y + n/2 Y^2"""
    al, ka, ga, de, mu, nu = rates
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    X0 = (mu + de) / A
    x, eta = X0 * xs, al / g
    a = A * (X0 - x) / (de * (1 + eta) + r)
    y, B = eta * a, r * a
    T, G = TG(rates)
    h1, h2 = (T + G) / 2 - 1, (T * G - 1) / 2
    M, ratio = 1 + h2 - h1, (r + de - A) / al
    k = B / (2 * A * x * a)
    return X0, x, a, y, k, k * ratio, k * (2 * A * M / eta ** 2 - ratio * de) / g


def vdot(rates, q, st, S):
    """V' straight from the model, relative to the sum of the absolute terms; S = (x/x*, a/a*, y/y*)"""
    al, ka, ga, de, mu, nu = rates
    X0, x, a, y, k, p, n = st
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    s, e, v = S.T
    J = r * a * s * ((1 - q) * e + q * v)
    dx, da, dy = A * (X0 - x * s) - de * (a * e + y * v) - J, J - r * a * e, al * a * e - g * y * v
    U, Y, dU = x * (s - 1) + a * (e - 1), y * (v - 1), dx + da
    t = np.array([(1 - 1 / e) * da, q * r / al * (1 - 1 / v) * dy, (k * U + p * Y) * dU, (p * U + n * Y) * dy])
    return t.sum(0) / (np.abs(t).sum(0) + 1e-300)


def attack(rates, q, st):
    X0, eq = st[0], np.array(st[1:4])
    N = 5000
    S = np.vstack([np.exp(rng.normal(size=(N, 3)) * rng.choice([.01, .1, 1, 3], size=(N, 1))),
                   np.exp(rng.uniform(np.log(1e-8), 0, (N, 3))) / eq])

    def ok(S):
        return (S @ eq < 1) & (S[:, 0] * eq[0] <= X0) & (np.abs(S - 1).max(1) > 1e-3)
    S = S[ok(S)]
    b = S[np.argsort(-vdot(rates, q, st, S))[:120]]
    for _ in range(20):
        c = b * np.exp(rng.normal(size=b.shape) * rng.choice([.003, .03, .3], size=(len(b), 1)))
        c = np.where(ok(c)[:, None], c, b)
        b = np.where((vdot(rates, q, st, c) > vdot(rates, q, st, b))[:, None], c, b)
    return vdot(rates, q, st, b).max()


def gap(rates):
    al, ka, ga, de, mu, nu = rates
    if nu > ka and ka != ga:
        return 1
    return 2 if ka > ga and de * (ka - nu) >= (ga - nu) * (al + ka - nu) else 0


if __name__ == '__main__':
    for L in (.5, 1, 2):
        c = np.zeros((3, 2), int)
        for _ in range(40000):
            p = draw(L)
            c[gap(p), int(covered(p))] += 1
        print(f'rates e^(+-{L}): share of gap 1 covered {c[1, 1] / c[1].sum():.3f}, of gap 2 {c[2, 1] / c[2].sum():.3f}')
    end, res = time.time() + float(sys.argv[2]), {'theorem': [], 'control: outside (B), same formulas': []}
    while time.time() < end:
        for name in res:
            while True:
                p = draw(1.5)
                if covered(p) == (name == 'theorem'):
                    break
            xs = 1 - 10 ** rng.uniform(-4, 0) if rng.random() < .5 else 10 ** rng.uniform(-4, 0)
            st = setup(p, xs)
            res[name].append(max(attack(p, q, st) for q in (0, 1, rng.random())))
    for k, v in res.items():
        v = np.array(v)
        print(f"{k}: V' > 0 in {(v > 1e-9).sum()} of {len(v)}, largest relative value {v.max():.2e}")

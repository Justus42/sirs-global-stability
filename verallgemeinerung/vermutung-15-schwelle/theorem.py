"""Checks the q = 1 inequality of SATZ.md on the original model (the q = 0 half is the theorem of ../vermutung-15).

V = G(a) + (r/alpha) G(y) + S for R0 <= 1 + T/(T+G), stage 2 alone infectious.  Usage: python3 theorem.py SEED SECONDS
"""
import sys
import time

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))


def TG(p):
    al, ka, ga, de, mu, nu = p
    A, g = mu + nu + de, ga + mu
    return (al + ka + mu + de + de * al / g) / A, 1 + (al + ka - nu) / g


def draw(L):
    while True:
        p = np.exp(rng.uniform(-L, L, 6))
        p[4] *= rng.integers(2)
        p[5] *= rng.random() < .8
        if TG(p)[1] > 0:
            return p


def vdot(p, R0, S):
    al, ka, ga, de, mu, nu = p
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    T, G = TG(p)
    X0 = (mu + de) / A
    x = X0 / R0
    a = A * (X0 - x) / (r + de + de * al / g)
    y = al * a / g
    k = r / ((T + G) * A * x)
    q = k * (r + de - A) / al
    n = k / g * (A * (T * G + 1) * g * g / al ** 2 - de * (r + de - A) / al)
    s, e, v = S.T
    J = r * a * s * v
    dx, da, dy = A * (X0 - x * s) - de * (a * e + y * v) - J, J - r * a * e, al * a * e - g * y * v
    U, Y = x * (s - 1) + a * (e - 1), y * (v - 1)
    t = np.array([(1 - 1 / e) * da, r / al * (1 - 1 / v) * dy, (k * U + q * Y) * (dx + da), (q * U + n * Y) * dy])
    return t.sum(0) / (np.abs(t).sum(0) + 1e-300), np.array([x, a, y])


def worst(p, R0):
    eq = vdot(p, R0, np.ones((1, 3)) * 1.1)[1]

    def ok(S):
        return (S @ eq < 1) & (np.abs(S - 1).max(1) > 1e-3)
    S = np.vstack([np.exp(rng.normal(size=(5000, 3)) * rng.choice([.01, .1, 1, 3], size=(5000, 1))),
                   np.exp(rng.uniform(np.log(1e-9), 0, (5000, 3))) / eq])
    S = S[ok(S)]
    b = S[np.argsort(-vdot(p, R0, S)[0])[:120]]
    for _ in range(20):
        c = b * np.exp(rng.normal(size=b.shape) * rng.choice([.003, .03, .3], size=(len(b), 1)))
        c = np.where(ok(c)[:, None], c, b)
        b = np.where((vdot(p, R0, c)[0] > vdot(p, R0, b)[0])[:, None], c, b)
    return vdot(p, R0, b)[0].max()


if __name__ == '__main__':
    end, inside, outside = time.time() + float(sys.argv[2]), [], []
    lim = []
    while time.time() < end:
        p = draw(rng.choice([1, 2, 3]))
        if rng.random() < .5:
            p[3] *= np.exp(-rng.uniform(0, 6))      # long immunity
        T, G = TG(p)
        d = T / (T + G)
        lim.append(1 + d)
        inside.append(worst(p, 1 + d * (1 if rng.random() < .3 else 10 ** rng.uniform(-4, 0))))
        outside.append(worst(p, 1 + 20 * d))
    print('limit 1+T/(T+G), quantiles 5/25/50/75/95 %', np.round(np.quantile(lim, [.05, .25, .5, .75, .95]), 2))
    for k, v in (('theorem', inside), ('control, R0-1 twenty times the limit', outside)):
        v = np.array(v)
        print(f"{k}: V' > 0 in {(v > 1e-9).sum()} of {len(v)}, largest relative value {v.max():.2e}")

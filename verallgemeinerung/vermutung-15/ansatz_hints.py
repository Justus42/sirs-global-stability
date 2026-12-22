"""Hints, not proofs: which functions work when stage 2 infects as much as it likes?

V = theta G(x) + G(a) + (q r a*/(alpha a*)) G(y) + w1 U^2 + w2 Z^2 + w3 U Z,  U = x+a-x*-a*,  Z = z-z*,  z = 1-x-a-y.
V' is linear in q, so for a given theta the cases q = 0 and q = 1 suffice.  Births are absorbed in the other rates.
The quadratic part need not be positive: the state space is bounded and V grows without bound as a or y tends to 0.
Weights by linear programming on sampled states plus hill climbing on V'.  Control: weights that work, U^2 term with
wrong sign.  Usage: python3 ansatz_hints.py SEED SECONDS LOG_RANGE
"""
import sys
import time
from collections import Counter

import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(int(sys.argv[1]))
THETAS = (0, .25, .02, .1, .5, .75, 1)


def draw(L):
    al, ka, ga, de, nu = np.exp(rng.uniform(-L, L, 5))
    nu *= rng.random() < .7
    ka *= rng.random() < .8
    return al, ka, ga, de, nu, np.exp(rng.uniform(np.log(.01), np.log(.98))) * de / (de + nu)


def columns(p, q, theta, T):
    """V' = first column + weights * other columns, each row scaled; T = (x/x*, a/a*, y/y*)"""
    al, ka, ga, de, nu, xs = p
    r = al + ka
    a = (de * (1 - xs) - nu * xs) / (de * (1 + al / ga) + r)
    s, e, v = T.T
    y = al * a / ga
    J = r * a * s * ((1 - q) * e + q * v)
    dx = de * (1 - xs * s - a * e - y * v) - nu * xs * s - J
    da, dy = J - r * a * e, al * a * (e - v)
    U, Z = xs * (s - 1) + a * (e - 1), -xs * (s - 1) - a * (e - 1) - y * (v - 1)
    dU, dZ = dx + da, -dx - da - dy
    C = np.array([theta * (1 - 1 / s) * dx + (1 - 1 / e) * da + q * r / al * (1 - 1 / v) * dy,
                  2 * U * dU, 2 * Z * dZ, U * dZ + Z * dU]).T
    return C / (np.abs(C).sum(1, keepdims=True) + 1e-300)


def states(p, n, base=None):
    al, ka, ga, de, nu, xs = p
    a = (de * (1 - xs) - nu * xs) / (de * (1 + al / ga) + al + ka)
    eq = np.array([xs, a, al * a / ga])
    if base is None:
        T = np.vstack([np.exp(rng.normal(size=(n, 3)) * rng.choice([.01, .1, 1, 3], size=(n, 1))),
                       np.exp(rng.uniform(np.log(1e-7), 0, (n, 3))) / eq])
        return T[(T @ eq < 1) & (np.abs(T - 1).max(1) > 1e-5)]
    T = base * np.exp(rng.normal(size=base.shape) * rng.choice([.001, .01, .1, .5], size=(len(base), 1)))
    return np.where(((T @ eq < 1) & (np.abs(T - 1).max(1) > 1e-5))[:, None], T, base)


def worst(p, f):
    T = states(p, 4000)
    b = T[np.argsort(-f(T))[:100]]
    for _ in range(12):
        c = states(p, 0, b)
        b = np.where((f(c) > f(b))[:, None], c, b)
    return b


def weights(p, q, theta):
    pool = columns(p, q, theta, states(p, 2500))
    for _ in range(40):
        res = linprog([0, 0, 0, -1], np.c_[pool[:, 1:], np.ones(len(pool))], -pool[:, 0],
                      bounds=[(0, None), (0, None), (None, None), (None, 1)], method='highs')
        if res.status or res.x[3] < -1e-9:
            return None
        w = np.r_[1, res.x[:3]]
        R = columns(p, q, theta, worst(p, lambda T: columns(p, q, theta, T) @ w))
        if (R @ w).max() <= 1e-9:
            return w
        pool = np.vstack([pool, R[R @ w > 1e-9]])
    return None


if __name__ == '__main__':
    end, L = time.time() + float(sys.argv[2]), float(sys.argv[3])
    count, n, control = Counter(), 0, 0
    while time.time() < end:
        p = draw(L)
        n += 1
        for th in THETAS:
            w = weights(p, 0, th), weights(p, 1, th)
            if w[0] is not None and w[1] is not None:
                count[th] += 1
                bad = w[1] * [1, -1, 1, 1]
                f = lambda T: columns(p, 1, th, T) @ bad
                control += f(worst(p, f)).max() > 1e-9
                break
        else:
            print('no weights found: alpha %.3g kappa %.3g gamma %.3g delta %.3g nu %.3g x* %.3g' % p)
    print(f'rates e^(+-{L:g}): {n} parameter sets, first theta that works {dict(count)}, none {n - sum(count.values())}')
    print(f'control: {control} of {sum(count.values())} rejected')

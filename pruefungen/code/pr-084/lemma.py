"""Reviewer's direct attack on the lemma of PR 84, step 3: F(s, Z) < 0 for all admissible t, n, p, delta, Z and s != 1.

Floating point with local maximisation finds candidates (relative value F/min(psi, sqrt s)), the sign is then decided in fractions,
with sqrt(s) rational.  States down to s = 1e-24 are tested in fractions only, because there 1/s swamps floating point.
Usage: python3 lemma.py SEED SECONDS          Needs numpy.
"""
import sys
import time
from fractions import Fraction as Fr

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))


def F(t, n, p, d, S, lib):
    """value at the best admissible Z; S = sqrt(s)"""
    s, K = S * S, 1 + n
    e = t * (1 + K) / (K * K + K * t - p * t * t)
    Z = t * (s - 1) * (1 / s - e) / (2 * e)
    top = d - t * (s - 1)
    Z = np.clip(Z, -K, top) if lib else max(-K, min(top, Z))
    psi = 2 * S + 1 / s - 3
    return Z * (s - 1) * (1 / s - e) - n * (s - 1)**2 / s - psi + e * (p * t * (s - 1)**2 - Z * Z / t), psi


def params(x, dmax):
    """unit cube coordinates to admissible parameters"""
    t = np.clip(x[0], 1e-6, 7)
    n = np.clip(x[1], 0, 7 - t)
    pm = np.minimum(np.minimum(1 / 3, 1 / (3 * t)), 4 / (9 * t * t))
    p = np.where(t <= 1.5, np.clip(x[2], 0, 1) * pm, 0)
    d = np.clip(x[3], 1e-6, 1) * dmax
    c = np.clip(x[4], 0, 1)
    up = np.sqrt(1 + (1 + n + d) / t)
    S = np.where(c < .5, 1e-3 + (1 - 1e-3) * 2 * c, up**(2 * c - 1))
    return t, n, p, d, np.where(np.abs(S - 1) < 1e-4, 1.0001, S)


def attack(dmax, seconds):
    end, worst, bad, tot, exact = time.time() + seconds, -9., 0, 0, 0

    def f(x):
        v = params(x, dmax)
        val, psi = F(*v, True)
        return val / np.minimum(psi, v[4])
    while time.time() < end:
        N = 20000
        x = np.array([np.where(rng.random(N) < .5, 10**rng.uniform(-5, .85, N), 1.5 * rng.random(N)), 6 * rng.random(N)**3 * (rng.random(N) < .6),
                      1.4 * rng.random(N), 1.3 * rng.random(N), rng.random(N)])
        v = f(x)
        i = np.argsort(-v)[:1500]
        x, v = x[:, i], v[i]
        for _ in range(60):
            y = x + rng.normal(size=x.shape) * 10**rng.uniform(-4, -.5, (1, x.shape[1]))
            w = f(y)
            x, v = np.where(w > v, y, x), np.maximum(v, w)
        worst, tot = max(worst, v.max()), tot + N
        for j in np.argsort(-v)[:20]:
            q = [Fr(float(u)) for u in params(x[:, j], dmax)]
            exact += 1
            bad += F(*q, False)[0] >= 0
    return tot, exact, bad, worst


if __name__ == '__main__':
    sec = float(sys.argv[2])
    tot, ex, bad, worst = attack(1 / 6, .7 * sec)
    print(f'lemma: {tot} starts, worst {ex} states decided in fractions, F >= 0 in {bad}, largest F/min(psi, sqrt s) = {worst:.4f}')
    bad = 0
    for _ in range(3000):
        t, n, p, d, _S = [Fr(float(u[0])) for u in params(rng.random((5, 1)) * np.array([[1.5], [5], [1.2], [1.2], [1]]), 1 / 6)]
        S = Fr(1, 10**int(rng.integers(3, 13)))
        bad += F(t, n, p, d, S, False)[0] >= 0
    print(f'       small s (1e-24 to 1e-6), fractions only: F >= 0 in {bad} of 3000')
    for dm in (.25, .3, .5):
        tot, ex, bad, worst = attack(dm, .1 * sec)
        print(f'control delta up to {dm}: F >= 0 in {bad} of {ex} states decided in fractions, largest {worst:.4f}')

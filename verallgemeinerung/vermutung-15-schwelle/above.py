"""Hint, not a proof: one explicit function for kappa < gamma and R0 >= 1 + T/(T+G), any nu < alpha+kappa+gamma.

V = G(x) + G(a) + (q r a*/(alpha a*)) G(y) + k G(z) + r a*/((1-t) r) [ln((1-t) v + t e) - (1-t) ln v - t ln e],
t = min(gamma/r, 1) (0.9999 instead of 1), k = delta z*/max(b, (delta+b) z*), b = r a*/(a*+y*).
Births are absorbed in the other rates.  V' is linear in q, so q = 0 and q = 1 suffice.
Controls: k/3 instead of k, and R0 close to 1.  Usage: python3 above.py SEED SECONDS
"""
import sys
import time

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))


def draw(L):
    while True:
        al, ka, ga, de, nu = np.exp(rng.uniform(-L, L, 5))
        nu, ka = nu * (rng.random() < .85), ka * (rng.random() < .8)
        if rng.random() < .5:
            de, nu = de * np.exp(-rng.uniform(0, 5)), nu * np.exp(-rng.uniform(0, 5))   # long immunity
        if ka < ga and nu < al + ka + ga:
            return al, ka, ga, de, nu


def limit(p):
    al, ka, ga, de, nu = p
    T, G = (al + ka + de + de * al / ga) / (nu + de), 1 + (al + ka - nu) / ga
    return T / (T + G)


def eqm(p, R0):
    al, ka, ga, de, nu = p
    x = de / (nu + de) / R0
    a = (nu + de) * x * (R0 - 1) / (al + ka + de + de * al / ga)
    return np.array([x, a, al * a / ga])


def vdot(p, q, eq, S, kf=1.):
    al, ka, ga, de, nu = p
    x, a, y = eq
    r, z = al + ka, 1 - x - a - y
    s, e, v = S.T
    zz = 1 - S @ eq
    B, b = r * a, r * a / (a + y)
    J = B * s * ((1 - q) * e + q * v)
    dx, de_, dv = de * zz - nu * x * s - J, J / a - r * e, ga * (e - v)
    dz = -(dx + a * de_ + y * dv)
    t, k = min(ga / r, .9999), kf * de * z / max(b, (de + b) * z)
    m = (1 - t) * v + t * e
    c = np.array([(1 - 1 / s) * dx, (1 - 1 / e) * a * de_, q * B / (al * a) * (1 - 1 / v) * y * dv, k * (1 - z / zz) * dz,
                  B / ((1 - t) * r) * (((1 - t) * dv + t * de_) / m - (1 - t) * dv / v - t * de_ / e)])
    return c.sum(0) / (np.abs(c).sum(0) + 1e-300)


def worst(p, q, R0, kf=1.):
    eq = eqm(p, R0)

    def ok(S):
        return (S @ eq < 1 - 1e-12) & (np.abs(S - 1).max(1) > 1e-3)
    n = 3000
    M, f = eq[1] + eq[2], 1 / (1 + np.exp(rng.normal(size=n) * 5))
    I = 10 ** rng.uniform(np.log10(M) - 1, 0, n)
    S = np.vstack([np.exp(rng.normal(size=(n, 3)) * rng.choice([.01, .1, 1, 3], size=(n, 1))),
                   np.exp(rng.uniform(np.log(1e-8), 0, (n, 3))) / eq,
                   np.c_[rng.random(n) / eq[0], I * f / eq[1], I * (1 - f) / eq[2]]])
    S = S[ok(S)]
    b = S[np.argsort(-vdot(p, q, eq, S, kf))[:120]]
    for _ in range(25):
        c = b * np.exp(rng.normal(size=b.shape) * rng.choice([.001, .01, .1, .5], size=(len(b), 1)))
        c = np.where(ok(c)[:, None], c, b)
        b = np.where((vdot(p, q, eq, c, kf) > vdot(p, q, eq, b, kf))[:, None], c, b)
    return vdot(p, q, eq, b, kf).max()


if __name__ == '__main__':
    end, res, gap1 = time.time() + float(sys.argv[2]), {k: [] for k in ('above the limit', 'control k/3', 'control R0 near 1')}, 0
    while time.time() < end:
        p = draw(rng.choice([1.5, 3]))
        gap1 += p[4] > p[1]
        d = limit(p) * np.exp(rng.exponential() * rng.choice([0, .1, 1, 3]))
        for q in (0, 1):
            res['above the limit'].append(worst(p, q, 1 + d))
        res['control k/3'].append(worst(p, 1, 1 + d, 1 / 3))
        near = 10 ** rng.uniform(-4, -1) * limit(p)
        res['control R0 near 1'].append(max(worst(p, q, 1 + near) for q in (0, 1)))
    print('rate sets', len(res['control k/3']), 'of which nu > kappa', gap1)
    for k, v in res.items():
        v = np.array(v)
        print(f"{k}: V' > 0 in {(v > 1e-8).sum()} of {len(v)}, largest relative value {v.max():.2e}")

"""Floating point attack on the theorem of SATZ.md section 3: is V' < 0 everywhere, computed from the model itself?

V' is written in s, e, v (ratios to the equilibrium); local maximisation with L-BFGS from random, extreme and
near-equilibrium starts. Control: the same V with a true q above the bound. Usage: attack.py SEED SETS
"""
import sys

import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(int(sys.argv[1]))
OM = np.r_[0, np.logspace(-6, 6, 3000)]
TS = np.logspace(-3, 3, 300)[:, None]


def frequency(A, r, g, de, al):
    l = 1j * OM
    H, L = (l + r + de + de * al / (l + g)) / (l + A), np.abs(g / (l + g)) ** 2
    q = (H.real / (TS * abs(H) ** 2 / 2 + (1 + L) / (2 * TS))).min(1)
    i = q.argmax()
    m, h = min(1, (A * (r + de) - de * al) / A ** 2), max(1, (r + de) / A) + de * al / (g * A)
    return q[i], TS[i, 0], m / (np.sqrt(2) * h)


def riccati(M, n, F):
    F = F + 1e-7 * np.abs(F).max() * np.eye(3)
    Q, S, R = F[:2, :2], F[:2, 2:], F[2, 2]
    Ac = M - n @ S.T / R
    lam, U = np.linalg.eig(np.block([[Ac, -n @ n.T / R], [-(Q - S @ S.T / R), -Ac.T]]))
    U = U[:, np.argsort(lam.real)[:2]]
    P = np.real(U[2:] @ np.linalg.inv(U[:2]))
    return (P + P.T) / 2


def make(rates, q, t, xs):
    al, ka, ga, de, mu, nu = rates
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    X0 = (mu + de) / A
    xs = xs * X0
    a = (mu + de - A * xs) / (de * (1 + al / g) + r)
    y = al * a / g
    T = t * xs / a
    s, e, v = np.array([1, 0, -1]) / xs, np.array([0, 0, 1]) / a, np.array([0, 1, 0]) / y
    F = (np.outer(s, e) + np.outer(e, s)) / 2 + q * (T * np.outer(s, s) + (np.outer(e, e) + np.outer(v, v)) / T) / 2
    P = riccati(np.array([[-A, -de], [0, -g]]), np.array([[A - r - de], [al]]), F)      # V divided by B
    return A, r, g, X0, xs, a, y, P


def worst(rates, q, par):
    al, ka, ga, de, mu, nu = rates
    A, r, g, X0, xs, a, y, P = par
    bA, bI = (1 - q) * r / xs, q * r * a / (xs * y)

    def f(z):                                     # -(V'/B) / (squared distance measure), to be minimised
        x, I, Y = xs * np.exp(z[0]), a * np.exp(z[1]), y * np.exp(z[2])
        J = x * (bA * I + bI * Y)
        dx, dI, dY = mu - J - (mu + nu) * x + de * (1 - x - I - Y), J - r * I, al * I - g * Y
        u, w = x + I - xs - a, Y - y
        vd = (1 - a / I) * dI / (r * a) + q / (al * a) * (1 - y / Y) * dY
        vd += 2 * ((P[0, 0] * u + P[0, 1] * w) * (dx + dI) + (P[0, 1] * u + P[1, 1] * w) * dY)
        return -vd / ((x / xs - 1) ** 2 + (I / a - 1) ** 2 + (Y / y - 1) ** 2 + 1e-12)

    best = np.inf
    lo = np.log(1e-9)
    bnd = [(lo, np.log(1 / xs)), (lo, np.log(1 / a)), (lo, np.log(1 / y))]
    pts = np.vstack([rng.normal(size=(40, 3)) * rng.choice([.01, .3, 2], size=(40, 1)),
                     rng.uniform(0, 1, (40, 3)) * [b[1] - lo for b in bnd] + lo])
    pts = np.clip(pts, lo, [b[1] for b in bnd])
    val = np.array([f(z) for z in pts])
    for z in pts[np.argsort(val)[:4]]:
        if np.abs(z).max() > 1e-3:
            best = min(best, minimize(f, z, bounds=bnd, method='L-BFGS-B', options={'maxiter': 60}).fun)
    return min(best, val.min())


if __name__ == '__main__':
    n = int(sys.argv[2])
    bad = {'theorem': 0, 'corollary q0': 0, 'control': 0}
    controls = notpd = 0
    qs = []
    for _ in range(n):
        rates = np.exp(rng.uniform(-3, 3, 6)) * [1, rng.random() < .8, 1, 1, rng.random() < .5, rng.random() < .8]
        al, ka, ga, de, mu, nu = rates
        qmax, t, q0 = frequency(mu + nu + de, al + ka + mu, ga + mu, de, al)
        assert 0 < q0 <= qmax * (1 + 1e-3) and qmax <= 1 / np.sqrt(2) + 1e-9
        qs.append(qmax)
        xs = rng.choice([1 - 10 ** rng.uniform(-3, 0), 10 ** rng.uniform(-3, 0)])
        for name, q in (('theorem', .97 * qmax), ('corollary q0', .97 * q0)):
            par = make(rates, q, t, xs)
            notpd += np.linalg.eigvalsh(par[-1]).min() <= 0
            bad[name] += worst(rates, q, par) < 0
        q = .97 * qmax
        if 4 * q < 1:
            controls += 1
            bad['control'] += worst(rates, 4 * q, make(rates, q, t, xs)) < 0
    print('sets', n, 'controls', controls, 'P not positive definite', notpd, "sets with V' > 0:", {k: int(b) for k, b in bad.items()})
    print('bound on q, quantiles 5/50/95 %', np.round(np.quantile(qs, [.05, .5, .95]), 3))

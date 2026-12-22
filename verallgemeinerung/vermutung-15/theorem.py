"""Checks the theorem in SATZ.md on the original model (births mu, vaccination nu), one city.

V = G(a) + (beta_I x* y*/(alpha a*)) G(y) + z' P z, z = (x+a-x*-a*, y-y*), in variables divided by X0.
P comes from the Riccati equation of the frequency condition (F). Usage: python3 theorem.py SEED SECONDS
"""
import sys
import time

import numpy as np
from scipy.linalg import solve_continuous_are

rng = np.random.default_rng(int(sys.argv[1]))
OM = np.r_[0, np.logspace(-7, 7, 6000)]


def draw():
    al, ka, ga, de, mu, nu = np.exp(rng.uniform(-3, 3, 6))
    mu *= rng.integers(2)
    nu *= rng.random() < 0.8
    ka *= rng.random() < 0.8
    return al, ka, ga, de, mu, nu


def freq(rates):
    al, ka, ga, de, mu, nu = rates
    A, r, g, l = mu + nu + de, al + ka + mu, ga + mu, 1j * OM
    H = (l + r + de * (1 + al / (l + g))) / (l + A)
    return H, np.abs(g / (l + g)) ** 2


def best(rates):
    """largest q allowed by (F), and the t (in units of x*/a*) that gives it"""
    H, L = freq(rates)
    ts = np.logspace(-4, 4, 400)[:, None]
    q = (H.real / (ts * np.abs(H) ** 2 / 2 + (1 + L) / (2 * ts))).min(1)
    i = q.argmax()
    return q[i], ts[i, 0]


def setup(rates, q, xs, t):
    al, ka, ga, de, mu, nu = rates
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    a = A * (1 - xs) / (de * (1 + al / g) + r)
    y = al * a / g
    # quadratic form F(z, a_hat) = sigma eps + q (T sigma^2/2 + (eps^2+v^2)/(2T)), T = t x*/a*
    T = t * xs / a
    s = np.array([1, 0, -1]) / xs
    e = np.array([0, 0, 1]) / a
    v = np.array([0, 1, 0]) / y
    F = (np.outer(s, e) + np.outer(e, s)) / 2 + q * (T * np.outer(s, s) + (np.outer(e, e) + np.outer(v, v)) / T) / 2
    F = F * r * a + 1e-7 * np.diag([1, 1, 1]) * r * a
    M = np.array([[-A, -de], [0, -g]])
    B = np.array([[A - de - r], [al]])
    P = solve_continuous_are(M, B, F[:2, :2], F[2:, 2:], s=F[:2, 2:])
    return a, y, P


def vdot(rates, q, xs, a, y, P, S):
    """derivative of V taken straight from the model; returned relative to the sum of the absolute terms"""
    al, ka, ga, de, mu, nu = rates
    A, r, g = mu + nu + de, al + ka + mu, ga + mu
    bA, bI = (1 - q) * r / xs, q * r * a / (xs * y)
    X, I, Y = S.T
    J = X * (bA * I + bI * Y)
    dx, da, dy = A * (1 - X) - de * (I + Y) - J, J - r * I, al * I - g * Y
    z, dz = np.array([X + I - xs - a, Y - y]), np.array([dx + da, dy])
    terms = np.array([(1 - a / I) * da, bI * xs * y / (al * a) * (1 - y / Y) * dy, 2 * np.einsum('in,ij,jn->n', z, P, dz)])
    return terms.sum(0) / (np.abs(terms).sum(0) + 1e-300)


def attack(rates, q, xs, a, y, P):
    f = lambda S: vdot(rates, q, xs, a, y, P, S)
    n = 6000
    w = rng.choice([0.003, 0.05, 0.5, 2, 5], size=(n, 1))
    S = np.exp(rng.normal(size=(n, 3)) * w) * [xs, a, y]
    S = np.vstack([S, np.exp(rng.uniform(np.log(1e-8), np.log(20), (n, 3)))])
    S = S[np.abs(S / [xs, a, y] - 1).max(1) > 1e-3]
    b = S[np.argsort(-f(S))[:150]]
    for _ in range(25):
        c = b * np.exp(rng.normal(size=b.shape) * rng.choice([0.003, 0.03, 0.3], size=(len(b), 1)))
        c = np.where((np.abs(c / [xs, a, y] - 1).max(1) > 1e-3)[:, None], c, b)
        b = np.where((f(c) > f(b))[:, None], c, b)
    return f(b).max()


if __name__ == '__main__':
    end = time.time() + float(sys.argv[2])
    res = {'theorem, q = 0.98 of the bound': [], 'theorem, q uniform below the bound': [], 'control: same V, true q = min(1, 6 x bound)': []}
    qs, crude, gaps = [], [], 0
    while time.time() < end:
        rates = draw()
        qmax, t = best(rates)
        H, _ = freq(rates)
        qs.append(qmax)
        crude.append(H.real.min() / (np.sqrt(2) * np.abs(H).max()) / qmax)
        al, ka, ga, de, mu, nu = rates
        gaps += nu > ka and ka != ga
        xs = 1 - 10 ** rng.uniform(-4, 0) if rng.random() < 0.5 else 10 ** rng.uniform(-4, 0)
        for name, f in zip(res, (0.98, rng.random(), 0.98)):
            q = min(f * qmax, 1)
            a, y, P = setup(rates, q, xs, t)
            assert np.linalg.eigvalsh((P + P.T) / 2).min() > 0
            res[name].append(attack(rates, min(1, 6 * qmax) if 'control' in name else q, xs, a, y, P))
    print('parameter sets', len(qs), 'of which in gap 1 (nu > kappa)', gaps)
    print('largest allowed share q: quantiles 5/25/50/75/95 %', np.round(np.quantile(qs, [.05, .25, .5, .75, .95]), 3))
    # examples per day: slow waning, gap 1 (nu > kappa) and gap 2 (kappa > gamma)
    for ex in ((.2, .005, .15, 1 / 180, 0, .01), (.2, .2, .05, 1 / 180, 0, 0)):
        print("example", np.round(ex, 4), "largest allowed share q", round(best(ex)[0], 3))
    print('simple bound min Re H/(sqrt2 max|H|) divided by it, max', round(max(crude), 4))
    for k, v in res.items():
        v = np.array(v)
        print(f"{k}: V' > 0 in {(v > 1e-9).sum()} of {len(v)}, largest relative value {v.max():.2e}")

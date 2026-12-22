"""Check of the formula for V' in pull request 26, written from the plain-text claim only.

Exact rational rates and states (the equilibrium is chosen, the rates follow), logarithms with 60 digits.
Then the same function V for related models that are known to oscillate: it has to fail there.
Needs mpmath and numpy. Runs in a few seconds.
"""
import random
from fractions import Fraction as F

import mpmath as mp
import numpy as np

mp.mp.dps = 60
rnd = random.Random(1)


def balancing(A):
    """Solve c_i * sum_j A_ij = sum_j c_j A_ji exactly, sum c = 1."""
    n = len(A)
    M = [[(sum(A[i]) if i == j else F(0)) - A[i][j] for i in range(n)] for j in range(n)]
    M[0], b = [F(1)] * n, [F(1)] + [F(0)] * (n - 1)
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0)
        M[i], M[p], b[i], b[p] = M[p], M[i], b[p], b[i]
        pv = M[i][i]
        M[i], b[i] = [v / pv for v in M[i]], b[i] / pv
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]
                M[r], b[r] = [u - f * v for u, v in zip(M[r], M[i])], b[r] - f * b[i]
    return b


def simplex():
    a, b, c = [rnd.choice([1, 10, 100, 1000, 10**5]) * rnd.randint(1, 50) for _ in range(3)]
    return F(a, a + b + c), F(b, a + b + c), F(c, a + b + c)


def m(q):
    return mp.mpf(q.numerator) / q.denominator


def h(a):
    return a - 1 - mp.log(a)


def ent(a):
    return a * mp.log(a) - a + 1


def formula(trials=400):
    worst, largest = mp.mpf(0), -mp.inf
    for _ in range(trials):
        n = rnd.choice([1, 2, 3, 4, 5])
        N = range(n)
        rate = lambda: F(rnd.randint(1, 1000), 1000) * rnd.choice([1, 10])
        W = [[rate() if j == (i + 1) % n or rnd.random() < .3 else F(0) for j in N] for i in N]
        X, Y, Z = zip(*[simplex() for _ in N])
        g = [X[i] * sum(W[i][j] * Y[j] for j in N) / Y[i] for i in N]
        d = [g[i] * Y[i] / Z[i] for i in N]
        A = [[X[i] * W[i][j] * Y[j] for j in N] for i in N]
        c = balancing(A)
        assert all(v > 0 for v in c)
        assert all(c[i] * sum(A[i]) == sum(c[j] * A[j][i] for j in N) for i in N)
        x, y, z = zip(*[simplex() for _ in N])
        dy = [x[i] * sum(W[i][j] * y[j] for j in N) - g[i] * y[i] for i in N]
        dz = [g[i] * y[i] - d[i] * z[i] for i in N]
        left = sum(m(c[i]) * (m((1 - X[i] / x[i]) * (-dy[i] - dz[i]) + (1 - Y[i] / y[i]) * dy[i])
                              + m(Y[i] * dz[i]) * mp.log(m(z[i] / Z[i]))) for i in N)
        terms = [m(c[i] * A[i][j]) * h(m(x[i] * y[j] * Y[i] / (X[i] * Y[j] * y[i]))) for i in N for j in N]
        terms += [m(c[i] * g[i] * Y[i]) * (m(1 - x[i]) * h(m(z[i] * X[i] / (Z[i] * x[i])))
                  + m(1 - X[i]) * ent(m(z[i] / Z[i])) + m(X[i]) * ent(m(x[i] / X[i]))) for i in N]
        assert min(terms) >= 0
        worst = max(worst, abs(left + sum(terms)) / (1 + abs(left)))
        largest = max(largest, left)
    print(f"formula: {trials} networks, worst deviation {mp.nstr(worst, 3)}, largest V' {mp.nstr(largest, 3)}")


def jacobian(f, v, s=1e-7):
    return np.array([(f(v + s * e) - f(v - s * e)) / (2 * s) for e in np.eye(len(v))]).T


def related():
    rng = np.random.default_rng(3)
    size = 200000
    for k in (1, 2, 3, 6):  # k immune stages, one city, gamma = 1
        X, Y, ZT = rng.dirichlet([1] * 3, size).T
        Z, Q = ZT / k, rng.dirichlet([1] * (k + 2), size)
        s, v, u = Q[:, 0] / X, Q[:, 1] / Y, Q[:, 2:] / Z[:, None]
        zd = Y[:, None] * (np.c_[v, u[:, :-1]] - u)
        V = (1 - 1 / s) * Y * (u[:, -1] - s * v) + (1 - 1 / v) * Y * (s * v - v) + Y * (np.log(u) * zd).sum(1)
        re = -9.
        for beta in np.linspace(1.1, 30, 60):
            for delta in np.logspace(-3, 1, 60):
                ys = (1 - 1 / beta) / (1 + 1 / delta)
                e = np.r_[ys, np.full(k, ys / (k * delta))]
                f = lambda w: np.r_[beta * (1 - w.sum()) * w[0] - w[0], k * delta * (
                    np.r_[w[0] / (k * delta), w[1:-1]] - w[1:])]
                re = max(re, np.linalg.eigvals(jacobian(f, e)).real.max())
        print(f"immune stages {k}: V' > 0 in {np.mean(V > 1e-12):.2%} of states, max Re(eigenvalue) {re:.2g}")
    for p in (1, 1.5, 2):  # new infections W x y^p, one city, gamma = 1
        X, Y, Z = rng.dirichlet([1] * 3, size).T
        x, y, z = rng.dirichlet([1] * 3, size).T
        s, v, u = x / X, y / Y, z / Z
        V = (1 - 1 / s) * Y * (u - s * v**p) + (1 - 1 / v) * Y * (s * v**p - v) + Y * np.log(u) * Y * (v - u)
        print(f"infection y^{p}: V' > 0 in {np.mean(V > 1e-12):.2%} of states")


formula()
related()

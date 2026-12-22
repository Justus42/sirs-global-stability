"""Floating point check, a hint and not a proof: V' <= 0 with V' taken from the original model with births.

Draws rates as in theorem 1 (kappa >= gamma, any R0 > 1) or theorem 2 (kappa < gamma), any share q of stage 2, builds V of
SATZ.md, section 4, and searches for a state with x <= X0 and V' > 0 (random states, also very close to the faces, then hill climbing).
Rates with nu + mu < Gamma and (gamma-nu)(alpha+kappa-nu) > delta (kappa-nu) (pull request 56) are skipped, as in the proof.
Controls: the same V for rates inside the skipped region, and for theorem 2 far above its bound on R0.
Usage: python3 theorem.py SEED SECONDS
"""
import sys
import time
from collections import Counter

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))


def draw2():
    """kappa < gamma, theorem 2: part (c) with any R0, or (N) and R0 up to the bound, often exactly on it"""
    while True:
        L = rng.choice([1, 2, 4])
        al, ka, ga, de, nu, mu = np.exp(rng.uniform(-L, L, 6))
        ka, ga = min(ka, ga) * (rng.random() < .7), max(ka, ga)
        nu *= rng.random() < .9
        mu *= rng.random() < .5
        M = Model((al, ka, ga, de, nu, mu, 2.), 0.)
        top = M.bound()
        if top > 1:
            R0 = min(top, 1e5) if rng.random() < .5 else 1 + np.exp(rng.uniform(np.log(1e-3), np.log(min(top, 1e5) - 1)))
            return al, ka, ga, de, nu, mu, R0


def draw(skipped=False):
    while True:
        L = rng.choice([1, 2, 4])
        al, ka, ga, de, nu, mu = np.exp(rng.uniform(-L, L, 6))
        ka, ga = max(ka, ga), min(ka, ga)
        nu *= rng.random() < .8
        mu *= rng.random() < .5
        R0 = 1 + np.exp(rng.uniform(np.log(1e-3), np.log(1e4)))
        G = (ga + mu) * (al + ka + mu) / (al + ga + mu)
        if (nu + mu < G and (ga - nu) * (al + ka - nu) > de * (ka - nu)) == skipped:
            return al, ka, ga, de, nu, mu, R0


class Model:
    def __init__(self, p, q):
        self.p, self.q = p, q
        al, ka, ga, de, nu, mu, R0 = p
        r, g = al + ka + mu, ga + mu
        self.r, self.g = r, g
        self.X0 = (mu + de) / (mu + nu + de)
        xs = self.X0 / R0
        a = (mu + de - (mu + nu + de) * xs) / (r + de * (1 + al / g))
        self.eq = np.array([xs, a, al * a / g])
        # beta_A, beta_I from q and x* (beta_A + alpha beta_I / g) = r
        self.bA, self.bI = (1 - q) * r / xs, q * r * g / (al * xs)
        # absorbed rates in units with Gamma = 1
        G = g * r / (al + g)
        self.G = G
        self.al, self.ka, self.ga, self.de, self.nu = al / G, (ka + mu) / G, g / G, de / G, (nu + mu) / G
        self.R = R0 - 1

    def field(self, Y):
        al, ka, ga, de, nu, mu, _ = self.p
        x, a, y = Y.T
        J = x * (self.bA * a + self.bI * y)
        return np.array([mu - J - (mu + nu) * x + de * (1 - x - a - y), J - self.r * a, al * a - self.g * y]).T

    def bound(self):
        """largest R0 allowed by theorem 2, 0 if it says nothing"""
        al, ka, ga, de, nu = self.al, self.ka, self.ga, self.de, self.nu
        m, A, e = al + ga, nu + de, al + ga + ka + de
        f = m + ka - 1
        if nu >= 1 and (1 - ka) * (nu - 1 + e) <= (nu - 1) * f**2 / (1 + de):
            return np.inf
        if nu * (f**2 / (1 + de) - (1 - ka)) + ka * e < m * (1 - 2 * np.sqrt(nu)):
            return 0
        return (1 + 2 * (max(m + ka, nu) if nu >= 1 else nu) / de)**2

    def forms(self):
        """symmetric matrices of S for q = 0 and q = 1 in (xi, xi')"""
        al, ka, ga, de, nu = self.al, self.ka, self.ga, self.de, self.nu
        m, A, e = al + ga, nu + de, al + ga + ka + de
        D0, Z0 = m * (1 + de), (nu - 1) / (1 + de)
        P, q0 = ka - nu, m * (1 - nu)
        gen = lambda a, b: np.array([[-b * D0, -a * D0], [-a * D0, -(b + a * e)]]) / 2
        SZ = np.array([[e * q0 + D0 * P, q0], [q0, P]]) / 2
        if ka < 1 and self.bound() < np.inf:
            Z = np.array([[e * D0, 0], [0, e]])
            b = nu - ka - Z0 * e
            S = gen(-Z0, b)
            S0 = S + Z / (1 + de) + m * (1 - np.sqrt(nu)) * np.array([[0, 1], [1, 0]])
            if nu >= 1 and nu < m + ka:
                return S0, S + (b * e + Z0 * D0) / e**2 * Z, 'theorem 2 (b)'
            return S0, S0, 'theorem 2 (a)'
        if nu >= 1:
            S = gen(-Z0, nu - ka - Z0 * e)
            return S, S, 'theorem 1, nu + mu >= Gamma' if ka >= 1 else 'theorem 2 (c)'
        mh = de * (1 - nu) / A
        if np.sqrt(1 + self.R) <= 2 / mh - 1:
            return SZ, SZ, 'theorem 1, nu + mu < Gamma, small R0'
        return SZ, gen(0, (q0 - P * A) / (1 + de)), 'theorem 1, nu + mu < Gamma, large R0'

    def Vdot(self, Y, factor=1.):
        """V'/B in time units 1/Gamma, and the sum of the sizes of its parts"""
        q, F = self.q, self.field(Y) / self.G
        (x, a, y), (dx, da, dy) = Y.T, F.T
        xs, as_, ys = self.eq
        B = self.r / self.G * as_          # = a* + y*
        s = x / xs
        psi = (self.de * (s - 1) + 2 * (np.sqrt(s) - 1)) / (1 + self.de)
        t1 = (1 - as_ / a) * da / B
        t2 = q * (1 - ys / y) * dy / (self.al * as_)
        t3 = psi * dx / B
        S0, S1, _ = self.forms()
        S = (1 - q) * S0 + q * S1
        X = np.array([x - xs, a - as_, y - ys]) / B       # deviations, unit a* + y* = 1
        dX = np.array([dx, da, dy]) / B
        al, m, A = self.al, self.al + self.ga, self.nu + self.de
        Mi = np.linalg.inv(np.array([[m * (self.nu - 1), self.nu - self.ka], [-al * A, -al]]))
        xi, dxi = Mi @ np.array([-X.sum(0), X[2]]), Mi @ np.array([-dX.sum(0), dX[2]])
        t4 = factor * self.de / (xs / B) * 2 * np.einsum('ik,ij,jk->k', xi, S, dxi)
        size = factor * self.de / (xs / B) * 2 * np.einsum('ik,ij,jk->k', abs(xi), abs(S), abs(dxi))
        return t1 + t2 + t3 + t4, abs(t1) + abs(t2) + abs(t3) + size


def states(M, n):
    full = np.r_[M.eq, 1 - M.eq.sum()]
    kind = rng.integers(0, 4, (n, 4))
    X = np.where(kind == 0, np.exp(rng.uniform(np.log(1e-9), 0, (n, 4))),
                 np.where(kind == 3, rng.random((n, 4)),
                          full * np.exp(rng.normal(size=(n, 4)) * rng.choice([1e-3, .01, .1, 1, 2], size=(n, 1)))))
    c = rng.integers(0, 5, n)
    for k in range(4):
        X[c == k, k] = 1 - np.delete(X[c == k], k, 1).sum(1)
    X[c == 4] /= X[c == 4].sum(1, keepdims=True)
    return X[(X > 0).all(1) & (X[:, 0] <= M.X0)][:, :3]


def climb(M, Y):
    X = np.c_[Y, 1 - Y.sum(1)]
    Z = X * np.exp(rng.normal(size=X.shape) * rng.choice([.001, .01, .1, .5, 1], size=(len(X), 1)) * (rng.random(X.shape) < .6))
    i, r = Z.argmax(1), np.arange(len(X))
    Z[r, i] = 0
    Z[r, i] = 1 - Z.sum(1)
    good = (Z > 0).all(1) & (Z[:, 0] <= M.X0)
    return np.where(good[:, None], Z[:, :3], Y)


def violated(M, factor=1.):
    def f(Y):
        v, size = M.Vdot(Y, factor)
        return v / size
    Y = states(M, 1500)
    Y = Y[np.argsort(-f(Y))[:80]]
    for _ in range(25):
        Z = climb(M, Y)
        Y = np.where((f(Z) > f(Y))[:, None], Z, Y)
    return f(Y).max() > 1e-9


if __name__ == '__main__':
    end, C = time.time() + float(sys.argv[2]), Counter()
    while time.time() < end:
        p = draw() if rng.random() < .5 else draw2()
        for q in (0., 1., rng.random()):
            M = Model(p, q)
            c = M.forms()[2]
            C[c, 'cases'] += 1
            if violated(M):
                C[c, 'V increases'] += 1
                print('VIOLATION', p, q)
        if 0 < M.bound() < 1e3 and M.ka < 1:
            top = Model(p[:-1] + (1 + 30 * M.bound(),), 1.)
            C['control: theorem 2, R0 thirty times the bound, q = 1', 'cases'] += 1
            C['control: theorem 2, R0 thirty times the bound, q = 1', 'V increases'] += violated(top)
        M = Model(draw(True), 1.)
        if 'large' in M.forms()[2]:
            C['control: region of PR 56, q = 1', 'cases'] += 1
            C['control: region of PR 56, q = 1', 'V increases'] += violated(M)
    for c in sorted({k[0] for k in C}):
        print(f"{c}: {C[c, 'cases']} cases, V increases somewhere in {C[c, 'V increases']}")

"""Floating point check, a hint and not a proof: V' <= 0 with V' taken from the original model with births.

Rates with kappa < gamma and nu > kappa, any share q of stage 2, any R0 > 1 (log-uniform from 1e-3 to 1e4 for R0 - 1).
Builds V of SATZ.md, sections 4 to 6, and searches for a state with x <= X0 and V' > 0 (random states, also very
close to the faces, then hill climbing).  Cases left to theorem 2 (a), (b) of ../vermutung-15-passivitaet are skipped.
Controls: a deliberately wrong choice (the function of the neighbouring case) must fail.
Usage: python3 theorem.py SEED SECONDS
"""
import importlib.util
import os
import sys
import time
from collections import Counter

import numpy as np

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("passivity", os.path.join(here, "../vermutung-15-passivitaet/theorem.py"))
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)            # Model (original vector field), states, climb
rng = old.rng


def sym(p, q, r):
    """matrix of p xi'^2 + 2 q xi xi' + r xi^2 in (xi, xi')"""
    return np.array([[r, q], [q, p]])


class Model(old.Model):
    def setup(self, force=None):
        al, ka, ga, de, nu, P = self.al, self.ka, self.ga, self.de, self.nu, self.R
        m, r, A, Si = al + ga, al + ka, nu + de, al + ka + ga
        D1, D0, h, Z0, B, f = Si + de, m * (1 + de), A / (1 + de), (nu - 1) / (1 + de), 1 - ka, Si - 1
        k, n1, ell, th = nu - ka, nu - 1, 1 / (h * P), nu / A
        b1, c1, N = k - Z0 * D1, (k - Z0 * D1) * D1 + Z0 * D0, A * D1 - D0
        # (z, y) = Mx (xi, xi')
        Mx = np.array([[m * n1, k], [-al * A, -al]])
        if abs(np.linalg.det(Mx)) < 1e-9 * abs(Mx).max()**2:
            return 'singular'
        Mi = np.linalg.inv(Mx)
        back = lambda S: Mi.T @ S @ Mi
        Sab = lambda a, b: sym(-(b + a * D1) / 2, -a * D0 / 2, -b * D0 / 2)
        FF = sym(D1, 0, D1 * D0)
        C = max(0, (1 + de) * c1 / N)
        weak = nu * (f**2 / (1 + de) - B) + ka * (Si + de) >= m * (1 - 2 * np.sqrt(nu))          # (N)
        if nu < 1:
            d = max(0, de / A * max(-n1, (1 + de) * b1**2 / c1) - 1)
            T, G = r * (1 + de) / A, 1 + (r - nu) / ga
            name = 'I, disc' if d == 0 or P > min(1.3, 1 + 7 / (4 * T)) else 'I, psi = 0'
        elif nu <= 4 * Si:
            name = 'II, old (b)' if P <= 4 * Si / de * (1 + Si / de) else 'II, beta' if C <= 1.85 else 'II, disc'
        elif weak:
            name = 'III, old (a)' if P <= 4 * nu / de * (1 + nu / de) else 'III, beta'
        else:
            name = 'III, corner, small R0' if P <= .4 else 'III, corner, beta'
        self.name = name
        name = force or name
        u = lambda s: s - 1
        self.psi = lambda s: (de * (s - 1) + 2 * (np.sqrt(s) - 1)) / (1 + de)
        if nu >= 1:             # disc with L1 = 0
            q1 = k * (ka + de) + m * B
            L2 = max(k**2 / q1, n1 / (1 + de))
            a, b = th * (1 + de) / P, th * (1 + de) / P * (1 - de * L2 / nu)
            Sd = de**2 * (L2 * sym(k / 2, m * n1 / 2, (k * D0 + D1 * m * n1) / 2) - sym(0, 0, k * m * n1))
        elif c1 > 0:
            a, b = 1 / P, -d / P
            Sd = -de * (1 + d) * h * Sab(-Z0, b1) - de**2 * (-Z0) * b1 * sym(1, 0, 0)
        if name == 'I, psi = 0':
            self.psi = lambda s: 0 * s
            g1 = A + ga
            S0 = r / ell * back(sym((g1 + D1) / 2, (ga * A + D0) / 2, (D1 * ga * A + D0 * g1) / 2))
            ys, tau = al / m, T / P
            Y1, vv = np.array([-r, -r + (G - 1) / ys]), np.array([0, 1 / ys])
            S1 = np.outer(Y1, Y1) / (2 * tau * A * (T - G + 1)) + np.outer(vv, vv) / (2 * tau * ga)
        elif name in ('I, disc', 'II, disc'):
            Lam = (1 if nu < 1 else 2) / ((1 + a) * (1 + b))
            self.psi = lambda s: np.maximum(u(s) / s, Lam * ((a + b) * u(s) - 2))
            S0 = S1 = Lam * back(Sd)
        elif name == 'III, corner, small R0':
            self.psi = u
            S0, S1 = P / (th * (1 + de)) * back(Sd), np.array([[de / (2 * nu * ell), 0], [0, 0]])
        elif 'beta' in name:
            j = C / (1 + de)
            S1 = de / ell * back(Sab(-Z0 - j, b1 - j * A))
            if name == 'III, corner, beta':
                S0 = P / (th * (1 + de)) * back(Sd)
            else:
                S0 = de / ell * back(Sab(-Z0, b1) + FF / (1 + de) + m * (1 - np.sqrt(nu)) * sym(0, 1, 0))
        else:
            return self.name
        self.S = (1 - self.q) * S0 + self.q * S1
        return self.name

    def Vdot(self, Y, factor=1.):
        q, F = self.q, self.field(Y) / self.G
        (x, a, y), (dx, da, dy) = Y.T, F.T
        xs, as_, ys = self.eq
        B = self.r / self.G * as_
        t1 = (1 - as_ / a) * da / B
        t2 = q * (1 - ys / y) * dy / (self.al * as_)
        t3 = self.psi(x / xs) * dx / B
        X, dX = np.array([x - xs, a - as_, y - ys]) / B, np.array([dx, da, dy]) / B
        w, dw = np.array([-X.sum(0), X[2]]), np.array([-dX.sum(0), dX[2]])
        t4 = 2 * np.einsum('ik,ij,jk->k', w, self.S, dw)
        size = 2 * np.einsum('ik,ij,jk->k', abs(w), abs(self.S), abs(dw))
        return t1 + t2 + t3 + t4, abs(t1) + abs(t2) + abs(t3) + size


def draw():
    while True:
        L = rng.choice([1, 2, 4])
        al, ka, ga, de, nu, mu = np.exp(rng.uniform(-L, L, 6))
        ka, ga = min(ka, ga) * (rng.random() < .5), max(ka, ga)
        mu *= rng.random() < .3
        G = (ga + mu) * (al + ka + mu) / (al + ga + mu)
        c = rng.random()
        if c < .35:             # kappa < nu, nu + mu < Gamma
            nu = ka + max(G - mu - ka, 0) * rng.random() * 10**(-rng.exponential())
        elif c < .5:            # nu + mu slightly above Gamma
            nu = max(G * (1 + 10**rng.uniform(-3, 0)) - mu, 0)
        elif c < .8:            # very fast vaccination, often (N) violated
            Si = (al + ka + ga + 2 * mu) / G
            nu = G * 4 * Si**2 * np.exp(rng.exponential() * 2)
            de = G * Si**2 * np.exp(rng.exponential() * 2)
        if nu > ka and ka < ga:
            return al, ka, ga, de, nu, mu, 1 + np.exp(rng.uniform(np.log(1e-3), np.log(1e4)))


wrong = {'I, disc': 'I, psi = 0', 'I, psi = 0': 'I, disc', 'II, disc': 'II, beta', 'III, beta': 'II, disc',
         'III, corner, small R0': 'II, disc', 'III, corner, beta': 'II, disc'}

if __name__ == '__main__':
    end, C = time.time() + float(sys.argv[2]), Counter()
    while time.time() < end:
        p = draw()
        for q in (0., 1., rng.random()):
            M = Model(p, q)
            c = M.setup()
            if 'old' in c or c == 'singular':
                C[c, 'skipped'] += 1            # no function of this folder here, V' is not computed
                continue
            C[c, 'cases'] += 1
            if old.violated(M):
                C[c, 'V increases'] += 1
                print('VIOLATION', c, p, q)
        if c in wrong:
            M = Model(p, 1.)
            M.setup(wrong[c])
            t = 'control: ' + c + ' with the function of ' + wrong[c]
            C[t, 'cases'] += 1
            C[t, 'V increases'] += old.violated(M)
    for c in sorted({k[0] for k in C}):
        if C[c, 'skipped']:
            print(f"{c}: {C[c, 'skipped']} drawn, NOT tested here")
        else:
            print(f"{c}: {C[c, 'cases']} cases, V increases somewhere in {C[c, 'V increases']}")
    new = [c for c in {k[0] for k in C} if not c.startswith('control')]
    print(f"tested: {sum(C[c, 'cases'] for c in new)} cases, V increases somewhere in {sum(C[c, 'V increases'] for c in new)}")

"""Floating point sampling of the inequalities that SATZ.md proves by hand.  A hint and an error detector, not a proof.

Each line: number of samples inside the stated range, smallest value of (right side - left side), must be >= 0.
The last line is a control and must be negative.
"""
import sys

import numpy as np

rng = np.random.default_rng(5)
n = 1500000
bad = 0


def report(name, cond, slack, control=False):
    global bad
    x = slack[cond]
    lo = x.min() if len(x) else np.nan
    ok = len(x) > 500 and (lo >= -1e-9) != control
    bad += not ok
    print(f"{'ok   ' if ok else 'WRONG'} {name}: {len(x)} samples, smallest slack {lo:.3g}", flush=True)


def rates(n, corner=False):
    r = 1 + np.exp(rng.uniform(-7, 7, n))
    ka = np.where(rng.random(n) < .4, 0, 1 - np.exp(-rng.exponential(size=n) * 2))
    ka = np.minimum(ka, 1 - 1e-6)
    ga = (r - ka) / (r - 1)
    m = r * ga
    de = np.exp(rng.uniform(-7, 9, n))
    if corner:
        de = (m + ka)**2 / (1 - ka) * np.exp(rng.uniform(-1, 9, n))
    return r, ka, ga, m, de


r, ka, ga, m, de = rates(n)
B, Si = 1 - ka, m + ka
b = np.sqrt(B)
report('sqrt m >= 1 + sqrt B', r > 0, np.sqrt(m) - 1 - b)
# case I
nu = ka + B * rng.random(n) * 10**(-rng.exponential(size=n))
T = lambda nu: r * (1 + de) / (nu + de)


def dd(nu):
    w, A = 1 - nu, nu + de
    E = m * w + A * B
    return de * E * E / (A * ((Si + de) * E - w * m * (1 + de))) - 1


report('I: d falls in nu', nu > ka, dd(ka) - dd(nu))
report('I: d <= 1/2', nu > ka, .5 - dd(nu))
report('I: d <= 5/13 + 35/(52 T)', nu > ka, 5 / 13 + 35 / 52 / T(nu) - dd(nu))
# psi = 0
TT = 1 + np.exp(rng.uniform(-5, 7, n))
y = (TT - 1) * rng.random(n)**rng.choice([.3, 1, 3], n)
X = TT - y
P = np.minimum(1.3, 1 + 7 / 4 / TT) * rng.random(n)**rng.choice([.01, .3, 1], n)
tau = TT / P
J, K = 4 * X * (1 + y) - 1, TT + (TT - 2) * y
for nm, bb in (('u in (-1,0)', rng.random(n)), ('u in (0,P)', -P * rng.random(n))):
    t = np.where(bb > 0, bb + (1 - bb) * rng.random(n), bb * 0 - (np.abs(bb) + (P - np.abs(bb)) * rng.random(n)))
    K2 = K + (1 - bb) * (2 * y - bb)
    report('psi = 0, q = 1, ' + nm, bb != 0, ((np.abs(bb) + tau * np.abs(t))**2 * J * (1 - bb) - 4 * K2 * tau * X * bb * (t - bb)) / (K2 * tau * X))
# case II
nu = 1 + np.exp(rng.uniform(-7, 5, n))
A, D1, h, Z0, f = nu + de, Si + de, (nu + de) / (1 + de), (nu - 1) / (1 + de), Si - 1
b1 = nu - ka - Z0 * D1
c1, N = b1 * D1 + Z0 * m * (1 + de), A * D1 - m * (1 + de)
C, x, th = (1 + de) * c1 / N, Si / de, nu / A
report('C <= 1 + Sigma/delta', nu > 1, 1 + x - C)
P0 = 4 * x * (1 + x)
report('II: C^2 (1 + theta/P) <= 4 if C <= 1.85', (nu <= 4 * Si) & (C <= 1.85) & (C > 0), 4 - C**2 * (1 + th / P0))
report('II: nu <= 3/2 if C > 1.85', C > 1.85, 1.5 - nu)
report('II: Sigma/delta > .85 if C > 1.85', C > 1.85, x - .85)
report('III: delta >= 10 Sigma if C > 1, nu > 4 Sigma', (nu > 4 * Si) & (C > 1), de - 10 * Si)
P = 6.29 * np.exp(rng.exponential(size=n) * 3)
A0, B0 = 1 + .5 * rng.random(n), rng.random(n)
s = .2 + (P + .8) * rng.random(n)**4
g = np.sqrt(s)
a, bq = A0 / P, B0 / P
L = 2 / ((1 + a) * (1 + bq))
report('II disc: (C2) for s >= 1/5', s > 0, (a + bq) / 2 + (2 * g + 1) / (g + 1)**2 - 1 / (4 * L * s) - L * (a - bq)**2 * s / 4)
s = .2 * rng.random(n)
w, g = 1 - s, np.sqrt(s)
report('II disc: s < 1/5, psi_v >= u/s and (C1)', s > 0, np.minimum(L * ((a + bq) * -w - 2) + w / s, L * (1 + a * w) * (1 + bq * w) - 2 * (1 - g)))
# corner
r, ka, ga, m, de = rates(n, True)
B, Si, al = 1 - ka, m + ka, r - ka
f = Si - 1
nu = np.maximum(4 * Si, (m / B)**2) * np.exp(rng.exponential(size=n) * rng.choice([.3, 3], n))
corner = (nu > 4 * Si) & (nu * (f**2 / (1 + de) - B) + ka * (Si + de) < m * (1 - 2 * np.sqrt(nu)))
A, D1, h, Z0 = nu + de, Si + de, (nu + de) / (1 + de), (nu - 1) / (1 + de)
eta = h / nu
b1 = nu - ka - Z0 * D1
C = (1 + de) * (b1 * D1 + Z0 * m * (1 + de)) / (A * D1 - m * (1 + de))
report('corner: delta >= 8', corner, de - 8)
report('corner: nu >= 55', corner, nu - 55)
report('corner: eta <= .13', corner, .13 - eta)
report('corner: eta m/B <= 1', corner, 1 - eta * m / B)
report('corner: alpha >= B', corner, al - B)
report('corner: C <= 1.025', corner, 1.025 - C)


def corner_slack(top):
    """relative size of -E1 for psi = u, S1 = delta z^2/(2 nu l), R0 - 1 <= top"""
    P = top * rng.random(n)**rng.choice([.01, 1, 4], n)
    u = np.where(rng.random(n) < .5, P * rng.random(n)**rng.choice([.1, 1, 4], n), -rng.random(n)**rng.choice([.1, 1, 4], n))
    as_, ys, chi, s = ga / m, al / m, ka / r, 1 + u
    D = rng.normal(size=n) * rng.choice([0, .01, .1, 1, 10], n)      # D = Y - 1, often near 0
    M = 1 - ((1 + de) * u / P + D) / de
    rho = np.exp(rng.normal(size=n) * rng.choice([.01, .1, .5, 2, 5], n))
    rho = np.where(rng.random(n) < .4, 1 / np.sqrt(np.maximum(s, 1e-9)) * np.exp(.1 * rng.normal(size=n)), rho)
    e = M / (as_ + ys * rho)
    v = rho * e
    fh = chi * e + (1 - chi) * v - 1
    H = s * rho + 1 / rho - 2 - u * (1 + fh) + v * u**2 + eta * P * D * (D - fh)
    size = s * rho + 1 / rho + 2 + abs(u * (1 + fh)) + v * u**2 + eta * P * abs(D) * (abs(D) + abs(fh))
    return corner & (M > 0) & (s > 0), H / size


report('corner: -E1 >= 0 for P <= 2/5 (relative)', *corner_slack(.4))
report('CONTROL (must fail): the same for P <= 4000', *corner_slack(4000), True)
print('errors:', bad)
sys.exit(bad)

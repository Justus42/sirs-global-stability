"""Exact (sympy) checks of the algebra in schutzverlauf-sirs/SATZ.md, and of the numeric Lemma 1.

Lemma 1 is additionally tested on its original claim, C(p,s) < 0 for 0 < p < x < s <= 1, by random
sampling plus local maximisation of a scale free version (floating point, a hint and no proof).
"""
import numpy as np
import sympy as sp
from scipy.optimize import minimize

S, x, r, p, z, c, d, k = sp.symbols("S x rho p z c d k", positive=True)
zero = lambda e: sp.simplify(sp.expand_log(sp.together(e), force=True)) == 0

phi = lambda x, S: (1 - x) * (1 - r / S) - (1 - r) * (sp.log(S) - sp.log(r))
h = lambda S: -phi(S, S)
G = phi(x, S) / (S - x)
print("S^2 h' = (S-rho)(S+1):", zero(S**2 * sp.diff(h(S), S) - (S - r) * (S + 1)))
print("(S-x)^2 dG/dx = -h(S):", zero((S - x) ** 2 * sp.diff(G, x) + h(S)))
f, g, M = 1 - x, 1 - p, lambda u: 1 - u - sp.log(u)
C1 = (1 - x) * phi(x, p) + (x - p) * phi(x, 1)
print("identity (4):", zero(C1 / (1 - r) - (-(r / (1 - r)) * g / p * f**2 + M(p) * f + g * sp.log(r))))
u = sp.symbols("u", positive=True)
A = sp.sqrt(u) * M(u) / (1 - u)
print("2u (ln A)':", zero(2 * u * sp.diff(A, u) / A - (1 + u) * (1 / (1 - u) - 2 / M(u))))

psi = lambda fh: (1 - fh) / (z * fh)
print("SIRS:", zero(psi(c * d / ((c + z) * (d + z))) - (1 / c + 1 / d + z / (c * d))))
w, a, b = sp.symbols("w a b", positive=True)
kap, q = w * a + (1 - w) * b, w * b + (1 - w) * a
pp = a * b / kap
fh = c / (c + z) * (w * a / (a + z) + (1 - w) * b / (b + z))
print("two protection classes:", zero(psi(fh) - 1 / c - (z + c + q - pp + (c - pp) * (q - pp) / (z + pp)) / (c * kap)))

rng = np.random.default_rng(1)
F = lambda x, S, r: (1 - x) * (1 - r / S) - (1 - r) * np.log(S / r)
sig = lambda v: 1 / (1 + np.exp(-v))


def ratio(v):
    """C(p,s) divided by the sum of absolute values of its parts; must stay < 0 away from x = rho."""
    r = sig(v[0])
    s = 1 if v[3] > 0 else sig(v[1]) + (1 - sig(v[1])) * np.exp(v[3])
    x = sig(v[1])
    p = x * sig(v[2])
    if not (p < x < s) or abs(x - r) < 1e-3 * r * (1 - r):
        return -1.0
    a, b = (s - x) * F(x, p, r), (x - p) * F(x, s, r)
    return (a + b) / (abs(a) + abs(b) + 1e-300)


worst = -1.0
for _ in range(3000):
    v = np.array([rng.uniform(-9, 9), rng.uniform(-9, 9), rng.uniform(-9, 9), rng.uniform(-6, 2)])
    m = minimize(lambda v: -ratio(v), v, method="Nelder-Mead", options={"maxiter": 250})
    worst = max(worst, -m.fun)
print("Lemma 1, largest normalised C(p,s) found (must be < 0):", f"{worst:.3e}")

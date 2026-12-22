"""Exact (sympy) recomputation of the proof of Theorem 14 of arXiv 2109.05122 (their notation).

Third additive compound of the Jacobian, conjugation with P = diag(R, c I, A, S), row sums h_1..h_4, and the
upper bounds hbar_i. Shows which logarithmic derivatives each row carries.
"""
from itertools import combinations

import sympy as sp

S, A, I, R = X = sp.symbols('S A I R', positive=True)
bA, bI, al, dA, dI, ga, mu, nu, c = sp.symbols('beta_A beta_I alpha delta_A delta_I gamma mu nu c', positive=True)
F = bA * A + bI * I
f = sp.Matrix([mu - F * S - (mu + nu) * S + ga * R, F * S - (al + dA + mu) * A, al * A - (dI + mu) * I,
               dA * A + dI * I + nu * S - (ga + mu) * R])
Jac = f.jacobian(X)


def compound(M, k):
    """k-th additive compound: derivative at 0 of the k-minors of 1 + h M"""
    h = sp.symbols('h')
    idx = list(combinations(range(M.rows), k))
    N = sp.eye(M.rows) + h * M
    return sp.Matrix(len(idx), len(idx), lambda i, j: sp.expand(N.extract(list(idx[i]), list(idx[j])).det()).coeff(h, 1))


P = sp.diag(R, c * I, A, S)                      # order of the minors: SAI, SAR, SIR, AIR
L = [f[k] / X[k] for k in range(4)]              # S'/S, A'/A, I'/I, R'/R
B = sp.diag(L[3], L[2], L[1], L[0]) + P * compound(Jac, 3) * P.inv() + mu * sp.eye(4)
B = B.applyfunc(sp.simplify)
print('off-diagonal entries of B:')
for i in range(4):
    print('  row', i + 1, [sp.factor(B[i, j]) for j in range(4) if j != i])
mod = {(i, j): (-1 if sp.factor(B[i, j]).could_extract_minus_sign() else 1) for i in range(4) for j in range(4) if i != j}
h = [B[i, i] + sum(mod[i, j] * B[i, j] for j in range(4) if j != i) for i in range(4)]
lS, lA, lI, lR = L
# slack = (bound with corrected coefficients of the logarithmic derivatives) - h_i, must be >= 0 for S <= 1, 0 < c < 1
slack = [
    (bA - dA - al - dI + lR + lS) - h[0],
    (-bA * A - nu - (1 - c) * (ga + mu) + lI + c * lR + lA) - h[1],
    (-bI * I - nu - dI - mu + (dI + mu) / c + lA + lR + lI / c) - h[2],
    (bA - dI + lS + lR + lA) - h[3],
]
want = [
    bA * (1 - S) + mu / S + mu,
    c * (dA * A + nu * S) / R + (1 - c) * (bI * I + bI * I * S / A),
    (dI * I + nu * S) / R,
    bA * (1 - S) + (dA * A + dI * I) / R,
]
for i in range(4):
    d = sp.simplify(slack[i] - want[i])
    print('row', i + 1, 'slack', want[i], '(difference to recomputed slack:', d, ')')

"""Check of pull request 10: for example E2 no classical weights a, b, c >= 0 work.

V' of the classical form is linear in the six weights. States s_k and factors t_k >= 0 with
sum_k t_k D_j(s_k) > 0 for all six coefficients D_j rule out all nonzero weights: some V'(s_k) is
positive. The states come from a linear program, the sums are then computed exactly.
"""
from fractions import Fraction as Q

import numpy as np
from scipy.optimize import linprog

R = range(2)
W, g, d = [[Q(5), Q(5)], [Q(5), Q(24, 5)]], [Q(1), Q(49, 50)], [Q(1, 89), Q(49, 4450)]
X, Y, Z = Q(1, 10), Q(1, 100), Q(89, 100)


def coefficients(y, z, num=Q):
    x, out = [1 - y[i] - z[i] for i in R], []
    for i in R:
        dy = x[i] * (num(W[i][0]) * y[0] + num(W[i][1]) * y[1]) - num(g[i]) * y[i]
        dz = num(g[i]) * y[i] - num(d[i]) * z[i]
        out += [-(x[i] - num(X)) * (dy + dz), (z[i] - num(Z)) * dz, (1 - num(Y) / y[i]) * dy]
    return out


rng = np.random.default_rng(3)
states = []
for _ in range(20000):
    kind = rng.integers(3)
    if kind == 0:
        y, z = 10 ** rng.uniform(-6, 0, 2), rng.uniform(0, 1, 2)
    elif kind == 1:
        y, z = .01 * np.exp(rng.normal(0, 1.5, 2)), .89 + rng.normal(0, .05, 2)
    else:
        y, z = 10 ** rng.uniform(-6, -1, 2), .89 + rng.normal(0, .01, 2)
    if (z >= 0).all() and (y + z <= 1).all():
        states.append((y, z))
A = np.array([coefficients(y, z, float) for y, z in states])
A /= np.abs(A).max(0)
norm = np.abs(A).max(1)
A /= norm[:, None]
n = len(states)
res = linprog(np.r_[np.zeros(n), -1], A_ub=np.c_[-A.T, np.ones(6)], b_ub=np.zeros(6),
              A_eq=[np.r_[np.ones(n), 0]], b_eq=[1], bounds=[(0, None)] * n + [(None, None)])

total, used = [Q(0)] * 6, 0
for k in np.flatnonzero(res.x[:n] > 1e-9):
    y, z = ([Q(float(v)).limit_denominator(10 ** 9) for v in part] for part in states[k])
    assert min(y) > 0 and min(z) >= 0 and all(y[i] + z[i] <= 1 for i in R)
    t = Q(float(res.x[k] / norm[k]))
    total, used = [s + t * c for s, c in zip(total, coefficients(y, z))], used + 1
print(f"E2: {used} states, all six exact sums positive:", min(total) > 0, ["%.2g" % float(c) for c in total])

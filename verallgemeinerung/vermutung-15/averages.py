"""Counterexample to the general criterion (H4) used in the proof of Theorem 14 of arXiv 2109.05122.

w' = B(t) w, B periodic, piecewise constant. Each row sum b_ii + sum_{j != i} |b_ij| has a negative time average,
nevertheless solutions grow. Computed with 40 digits (mpmath), no interval arithmetic.
"""
from mpmath import expm, matrix, mp, mpf

mp.dps = 40
s, l = mpf(1) / 100, mpf(99) / 100
P1, P2 = matrix([[-990, 1000], [0, -11]]), matrix([[10, 0], [0, -11]])
Q1, Q2 = matrix([[-11, 0], [1000, -990]]), matrix([[-11, 0], [0, 10]])
phases = [(s, P1), (l, P2), (s, Q1), (l, Q2)]
for i in range(2):
    rows = [B[i, i] + abs(B[i, 1 - i]) for _, B in phases]
    print('row', i + 1, 'average of the row sum', mp.nstr(sum(t * v for (t, _), v in zip(phases, rows)) / 2, 8))
M = mp.eye(2)
for t, B in phases:
    M = expm(B * t) * M
tr, det = M[0, 0] + M[1, 1], mp.det(M)
print('growth factor per period', mp.nstr((tr + mp.sqrt(tr * tr - 4 * det)) / 2, 8))

"""Nonlinear check, own scheme: cohorts on a grid da = dt, exact affine map per step and age group for J frozen
at the extrapolated midpoint.  Usage: simulate.py NAME near|far"""
import sys
from core import *
EX = {"M10": ([2, 2, 71], [4, 3, 1], [1, 4, 1], .1, [52] * 3, .03, 1), "M5": ([1.5, 1.5, 72], [5, 3, 1], [1, 5, 1], .2, [52] * 3, .05, 1),
      "M2": ([1, 1, 73], [15, 6, 1], [1, 15, 1], .5, [52] * 3, .04, 1), "bconst": ([1, 1, 73], [1, 1, 1], [1, 20, 1], .1, [52] * 3, .2, 1),
      "K": ([2, 2, 71], [4, 3, 1], [1, 1, 1], .1, [104, 26, 104], .03, 0)}
d, b, H, w, g, J, us = EX[sys.argv[1]]
m = 100; h = 1 / m; e = np.concatenate([[0], np.round(np.cumsum(d) * m).astype(int)]); n = e[-1]


def maps(P):
    M = np.zeros((3, 3, 3))
    for k in range(3):
        l = P * b[k]; M[k] = [[-l - w, -us * w, w], [l, -g[k], 0], [0, 0, 0]]
    return expm(M * h)


def step(s, i, P):                       # value at grid ages (k+1) h
    s0, i0 = np.r_[1., s[:-1]], np.r_[0., i[:-1]]; S, I = np.empty(n), np.empty(n)
    for k, E in enumerate(maps(P)):
        c = slice(e[k], e[k + 1]); S[c] = E[0, 0] * s0[c] + E[0, 1] * i0[c] + E[0, 2]; I[c] = E[1, 0] * s0[c] + E[1, 1] * i0[c] + E[1, 2]
    return S, I


HH = np.concatenate([np.full(e[k + 1] - e[k], float(H[k])) for k in range(3)])
E = maps(J); s, i = np.empty(n), np.empty(n); y = np.array([1., 0., 1.])
for k in range(3):
    for q in range(e[k], e[k + 1]): y = E[k] @ y; s[q], i[q] = y[:2]
c = J / (HH @ i)
if sys.argv[2] == "near": i = i * 1.02
else: s, i = np.full(n, .9), np.full(n, 1e-3)
p = q = c * (HH @ i); out = []
for t in range(200 * m):
    s, i = step(s, i, max(1.5 * p - .5 * q, 0)); q, p = p, c * (HH @ i); out.append(p / J)
x = np.array(out[-60 * m:]); pk = np.flatnonzero((x[1:-1] > x[:-2]) & (x[1:-1] >= x[2:]) & (x[1:-1] > 1)) / m
print(sys.argv[1:], f"last 60 of 200 years: J/J* from {x.min():.4g} to {x.max():.4g}, distances of peaks", np.round(np.diff(pk), 2)[:6])

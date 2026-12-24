"""Random one-city parameters: is the yearly rhythm the only one?  Compared with the
natural period T0 = 2 pi / sqrt(b y* (g + d)) of small waves without season.
usage: survey.py SEED"""
import sys
import numpy as np
from model import *

seed = int(sys.argv[1])
r = np.random.default_rng(seed)
EPS, M, N = [0.1, 0.3, 0.6, 1.0], 8, 100
P, S, n, info = [], [], [], []
for i in range(N):
    L, D, R = r.uniform(3, 14), 10 ** r.uniform(np.log10(0.2), np.log10(20)), 1 + 10 ** r.uniform(-0.7, 0.9)
    g, d = 365 / L, 1 / D
    y, z = equilibrium(R, g, d)
    info.append((L, D, R, TP / np.sqrt(R * g * y * (g + d))))
    for e in EPS:
        P.append(np.tile([R, g, d, e, 0, 0], (M, 1)))
        S.append(starts(M, 1000 * seed + i))
        n += [steps(R, g, e)] * M
o = many(np.vstack(S), np.vstack(P), np.array(n), 1500, 1e-5)
k = o[:, 0].astype(int).reshape(N, len(EPS), M)
print("# L D R0 T0 | number of the 8 starts that do not end in a yearly rhythm, for eps =", *EPS)
for q, kk in zip(info, k):
    print("%.2f %.3f %.3f %.4f " % q, *(kk != 1).sum(1))

"""Networks of 2 to 5 cities with different rates and seasons, against the same cities alone.
usage: cities.py SEED.  Force in city i: R_i g_i (1 + eps cos 2 pi (t - ph_i)) sum_j m_ij y_j,
rows of m sum to 1, share c from elsewhere.  Half of the networks: some cities have the
opposite season (ph = 1/2).  For each eps, 6 mixed starts."""
import sys
import numpy as np
from joblib import Parallel, delayed
from model import *

seed = int(sys.argv[1])
r = np.random.default_rng(seed)
M = 6


def job(m, P, ph, c, e, st):
    R, g, d = P.T
    A = np.array([r_ for r_ in c]) * (R * g)[:, None]
    o = np.zeros(m)
    n = int(max(steps(a, b, e) for a, b in zip(R, g)) * 0.7)
    s = np.column_stack([st[:, 0], o, st[:, 1]]).ravel()
    k, s, _ = net_settle(s, e + o, ph, A, np.zeros((m, m)), o, g, g, d, o, o, n, 1200, 1e-5)
    return k, np.log(s[0::3])


nets = []
for i in range(30):
    m = r.integers(2, 6)
    L, D = r.uniform(4, 10, m), 10 ** r.uniform(np.log10(0.5), np.log10(8), m)
    R = r.uniform(1.4, 5, m)
    P = np.column_stack([R, 365 / L, 1 / D])
    opp = i % 2
    ph = np.where(np.arange(m) < m / 2, 0, 0.5) if opp else np.zeros(m)
    c = 10 ** r.uniform(-3, -0.5)
    W = r.uniform(0.1, 1, (m, m))
    np.fill_diagonal(W, 0)
    W = (1 - c) * np.eye(m) + c * W / W.sum(1, keepdims=True)
    sts = [np.array([starts(1, 10 ** 6 * seed + 1000 * i + 10 * q + j)[0] for j in range(m)]) for q in range(M)]
    nets.append((m, P, ph.astype(float), c, W, opp, sts))
E_ = [0.05, 0.15, 0.3]
res = Parallel(4)(delayed(job)(N[0], N[1], N[2], N[4], e, st) for N in nets for e in E_ for st in N[6])
print("# cities, share from elsewhere, opposite season | per eps: periods alone (per city) -> periods coupled, distinct yearly rhythms")
q = 0
for N in nets:
    m, P, ph, c, W, opp, sts = N
    line = f"{m} {c:.4f} {opp} | "
    for e in E_:
        k = [res[q + j][0] for j in range(M)]
        f = [res[q + j][1] for j in range(M) if res[q + j][0] == 1]
        q += M
        same = all(np.abs(a - f[0]).max() < 1e-2 for a in f) if f else True
        S = np.vstack([starts(12, 3)] * m)
        PP = np.vstack([np.tile([*p, e, 0, 0], (12, 1)) for p in P])
        nn = np.concatenate([[steps(p[0], p[1], e)] * 12 for p in P])
        a = many(S, PP, nn, 1500, 1e-5)[:, 0].astype(int).reshape(m, 12)
        line += f"eps={e}: {[sorted(set(b.tolist())) for b in a]} -> {sorted(set(k))}{'' if same else ' TWO YEARLY'}; "
    print(line, flush=True)

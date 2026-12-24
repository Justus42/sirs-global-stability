"""Two rhythms for the same disease and the same weak season: the case shown in the
figure, recomputed with a second integrator (scipy DOP853, log y, tolerance 1e-11)."""
import numpy as np
from scipy.integrate import solve_ivp
from model import *
from joblib import Parallel, delayed

L, D, R, e = 4.8, 10, 1.3, 0.05
g, d = 365 / L, 1 / D


def flow(s, years):
    f = lambda t, s: [R * g * (1 + e * np.cos(TP * t)) * (1 - np.exp(s[0]) - s[1]) - g, g * np.exp(s[0]) - d * s[1]]
    return solve_ivp(f, (0, years), s, method="DOP853", rtol=1e-11, atol=1e-13).y[:, -1]


n = steps(R, g, e)
S = starts(400, 21)
o = many(S, np.tile([R, g, d, e, 0, 0], (400, 1)), np.full(400, n), 3000, 1e-7)
k = o[:, 0].astype(int)
print(f"infectious {L} days, protection {D} years, R0 = {R}, season +-{100 * e:.0f} %, 400 starts")


def refine(s, q):
    s = np.array([np.log(s[0]), s[1]])
    for _ in range(6):
        F = flow(s, q)
        J = np.column_stack([(flow(s + h, q) - F) / 1e-5 for h in (np.array([1e-5, 0]), np.array([0, 1e-5]))])
        s = s - np.linalg.solve(J - np.eye(2), F - s)
    return s, np.abs(np.linalg.eigvals(J)).max(), np.abs(flow(s, q) - s).max()


ks = sorted(set(k))
res = Parallel(4)(delayed(refine)(o[k == q][0, 4:], int(q)) for q in ks if q > 0)
for q, (s, m, err) in zip([q for q in ks if q > 0], res):
    a = o[k == q][0]
    print(f"  {q}-year rhythm: {np.mean(k == q) * 100:.0f} % of starts, mean {100 * a[3]:.4f} %, peak {100 * a[1]:.3f} %, "
          f"trough {100 * a[2]:.5f} %")
    print(f"     second integrator, Newton: log y = {s[0]:.8f}, z = {s[1]:.8f}, return error {err:.0e}, "
          f"largest multiplier over {q} years {m:.4f} ({'stable' if m < 1 else 'unstable'})")

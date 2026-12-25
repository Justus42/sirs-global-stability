"""Targeted search: push the parameters inside the published ranges towards instability.
Starts from the two least stable of 30 random points; Nelder-Mead on
the growth rate of the leading oscillation (local search, proves nothing).
usage: worst.py SET MATRIX SEED   (MATRIX: polymod, physical, a country of Mistry et al., or a POLYMOD country code)"""
import sys
from core import *
import contacts as ct
from ranges import BOX, build, point
from scipy.optimize import minimize

name, mat, seed = sys.argv[1], sys.argv[2], int(sys.argv[3])
C = (ct.polymod() if mat == "polymod" else ct.polymod(physical=True) if mat == "physical" else
     ct.polymod(mat, width=2) if mat in ct.ISO else ct.mistry(mat))
box = BOX[name]


def par(x):
    return point(name, np.clip(x, 0, 1))


def value(x):
    p = par(x)
    m, sus, inf = build(name, p)
    o = analyse(m, C, p["R0"], sus, inf, count=False)
    pen = np.sum(np.abs(x - np.clip(x, 0, 1)))
    return (9.0 if o["z"] is None or not o["ok"] else -o["z"].real) + pen


rng = np.random.default_rng(seed)
X = rng.uniform(0, 1, (30, len(box)))
v = [value(x) for x in X]
best = (9, None)
for i in np.argsort(v)[:2]:
    r = minimize(value, X[i], method="Nelder-Mead", options=dict(maxfev=90, initial_simplex=np.vstack(
        [X[i]] + [np.where(np.arange(len(box)) == j, X[i] + (.25 if X[i][j] < .5 else -.25), X[i]) for j in range(len(box))])))
    if r.fun < best[0]:
        best = (r.fun, r.x)
p = par(best[1])
m, sus, inf = build(name, p)
o = analyse(m, C, p["R0"], sus, inf)
print(name, mat, seed, "growth rate %.5f" % o["z"].real, "frequency %.4f" % o["z"].imag, "unstable", o["unstable"], o["count_ok"],
      {k: round(x, 4) for k, x in p.items()}, flush=True)

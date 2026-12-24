"""PR 182: positive control for theorem2.py.  Nets drawn with the CHECKED generator (network.py, 'one-way parts'), rates computed with OUR linearisation.
usage: oneway_control.py <folder einpendeln-wellen>"""
import sys, io, contextlib
import numpy as np
from theorem2 import ratio, spec
src = open(sys.argv[1] + "/network.py").read()
ns = {"np": np, "rng": np.random.default_rng(99)}
exec(src[src.index("def reciprocal"):src.index('print("== bound')], ns)
for kind in ("one-way parts", "reciprocal"):
    r = []
    for i in range(6000):
        P = ns["draw"](kind, ns["rng"].choice([.3, 1.]), .3)
        q = ratio(P)[0]
        if q < 9:
            r.append((q, i, P))
    r.sort(key=lambda t: t[0])
    v = np.array([t[0] for t in r])
    print("%-14s nets with swinging modes %d, below the bound %d, smallest %.4f" % (kind, len(v), (v < 1 - 1e-7).sum(), v[0]))
    if v[0] < 1:
        W, ga, de, nu = r[0][2]
        f, e = spec(W, ga, de, nu)
        print("  worst: n=%d f=%s de+nu=%s ga=%s\n  W=%s\n  rightmost swinging eigenvalue %s" % (len(f), np.round(f, 4), np.round(de + nu, 4), np.round(ga, 3), np.round(W, 3).tolist(), np.round(max(e[e.imag > 1e-6], key=lambda z: z.real), 5)))

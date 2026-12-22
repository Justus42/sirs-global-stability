"""Review of PR 4: case n = 3, "slow", k = 299 is counted as "weights found".
The weights found by the PR are refuted by an explicit state, and an own exact
certificate shows that no weights a, b, c >= 0 exist.
Usage: python pr004_misreport.py PATH_TO_numerik [N DISTRIBUTION K]"""
import sys
from fractions import Fraction as Q

import numpy as np

sys.path.insert(1, sys.argv[1])
from model import DISTRIBUTIONS, sample_parameters  # noqa: E402  (code under review)
from weights import System, find_weights  # noqa: E402  (code under review)

from sirs_exact import Search, ball, certify_nonneg, equilibrium_balls, row_balls  # noqa: E402

n, dist, k = (int(sys.argv[2]), sys.argv[3], int(sys.argv[4])) if len(sys.argv) > 2 else (3, "slow", 299)
rng = np.random.default_rng([4, n, list(DISTRIBUTIONS).index(dist), k])
W, g, d = (v.tolist() for v in sample_parameters(rng, n, dist))
print("W", W, "\ngamma", g, "\ndelta", d)
f = find_weights(System(*map(np.array, (W, g, d))), rng)
print("PR verdict:", f["status"], "margin", f["t"])
P = [[Q(v) for v in r] for r in W], [Q(v) for v in g], [Q(v) for v in d]
S = Search(W, g, d, seed=k)
kind, q, lam = S.run()
st, mult = S.certificate(q, lam)
ok, sums = certify_nonneg(*P, st, mult)
print("own certificate valid:", ok, "| column sums", [v.str(5) for v in sums])
for (y, z), m in zip(st, mult):
    print("  y", [float(v) for v in y], "z", [float(v) for v in z], "multiplier", float(m))
if f["status"] == "feasible":
    e = equilibrium_balls(*P)
    vals = []
    for s in st:
        v = sum(ball(Q(a)) * b for a, b in zip(f["w"], row_balls(e[3], e[:3], *s)))
        size = sum((abs(ball(Q(a)) * b) for a, b in zip(f["w"], row_balls(e[3], e[:3], *s))), ball(0))
        vals.append((v > 0, float(v.mid()), float((v / size).mid())))
    print("V' with the PR's own weights at these states (rigorously > 0?, value, relative):", vals)

"""Negative and positive controls for sirs_exact.py.
Usage: python pr004_selftest.py PATH_TO_numerik/results"""
import json
import random
import sys
from fractions import Fraction as Q

from sirs_exact import Search, ball, certify_nonneg, certify_signed, equilibrium_balls, row_balls

rnd = random.Random(1)
# 1. one city: the explicit weights are proven to work, so no certificate may exist
found = wrong = 0
for k in range(40):
    g, d = 10 ** rnd.uniform(-1, 1), 10 ** rnd.uniform(-2, 1)
    W = [[g * (1 + 10 ** rnd.uniform(-1, 1))]]
    S = Search(W, [g], [d], seed=k)
    found += S.run()[0] == "weights"
    P = [[Q(W[0][0])]], [Q(g)], [Q(d)]
    e = equilibrium_balls(*P)
    c = [1 / e[0][0], ball(P[2][0]) / (e[0][0] * ball(P[1][0])), ball(1)]
    st = []
    for _ in range(25):
        p = [rnd.randint(1, 999) for _ in range(3)]
        st.append(([Q(p[0], sum(p))], [Q(p[1], sum(p))]))
    wrong += sum(not sum(a * b for a, b in zip(c, row_balls(e[3], e[:3], *s))) < 0 for s in st)
    wrong += certify_nonneg(*P, st, [Q(1)] * 25)[0]
    wrong += certify_signed(*P, st[:4])[0]
print(f"one city: weights found {found}/40, false certificates or V' >= 0: {wrong}")
# 2. the stored certificate must fail for other rates and with a negative multiplier
with open(f"{sys.argv[1]}/p4_example_certificate.json") as f:
    c = json.load(f)
st, W = list(zip(c["y"], c["z"])), [[Q(str(v)) for v in r] for r in c["W"]]
g, d, lam = [Q(str(v)) for v in c["gamma"]], [Q(str(v)) for v in c["delta"]], [Q(v) for v in c["multipliers"]]
print("must be True :", certify_nonneg(W, g, d, st, lam)[0])
print("must be False:", certify_nonneg(W, [Q(1)] * 2, [Q(1)] * 2, st, lam)[0],
      certify_nonneg(W, g, d, st, [-lam[0]] + lam[1:])[0], certify_nonneg(W, g, d, st[:1], lam[:1])[0])

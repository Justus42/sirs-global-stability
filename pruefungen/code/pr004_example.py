"""Review of PR 4: is there really no choice of a, b, c for the example?
Usage: python pr004_example.py PATH_TO_numerik/results"""
import json
import sys
from fractions import Fraction as Q

from sirs_exact import Search, certify_nonneg, certify_signed, dec, equilibrium_balls

EX = ([["11.308", "10.113"], ["33.151", "3.262"]], ["2.965", "1.509"], ["0.094", "0.176"])
ID = ([["5", "5"], ["5", "5"]], ["1", "1"], ["0.01", "0.01"])

for name, (W, g, d) in dict(example=EX, identical=ID).items():
    W, g, d = [[Q(v) for v in r] for r in W], [Q(v) for v in g], [Q(v) for v in d]
    F = [[float(v) for v in r] for r in W], [float(v) for v in g], [float(v) for v in d]
    e = equilibrium_balls(W, g, d)
    print(f"== {name}: y* =", [v.str(20) for v in e[1]])
    # 1. the stored certificate: decimal parameters, binary parameters, whole box
    with open(f"{sys.argv[1]}/p4_{name}_certificate.json") as f:
        c = json.load(f)
    st = [([Q(v) for v in a], [Q(v) for v in b]) for a, b in zip(c["y"], c["z"])]
    lam = [Q(v) for v in c["multipliers"]]
    ok, s = certify_nonneg(W, g, d, st, lam)
    print("stored certificate, decimal parameters:", ok, "min", min(float(v.mid()) for v in s))
    B = [[Q(v) for v in r] for r in F[0]], [Q(v) for v in F[1]], [Q(v) for v in F[2]]
    print("stored certificate, binary parameters :", certify_nonneg(*B, st, lam)[0])
    for rad in ("1e-7", "1e-6", "1e-5", "1e-4", "5e-4"):
        print(f"stored certificate, all parameters +-{rad}:",
              certify_nonneg(W, g, d, st, lam, par_radius=Q(rad))[0])
    # 2. own search, own certificate
    S = Search(*F, seed=1)
    kind, q, l = S.run()
    print("own search:", kind, end=" ")
    if kind == "none":
        print("states", len(q), "certified:", certify_nonneg(W, g, d, *S.certificate(q, l))[0])
    # 3. weights of any sign
    S = Search(*F, signed=True, seed=2)
    kind, q, l = S.run(iters=80)
    print("own search, a, b, c of any sign:", kind, end=" ")
    if kind == "none":
        st = S.signed_certificate(q)
        ok, lam = certify_signed(W, g, d, st) if st else (None, None)
        print("certified:", ok, "smallest multiplier",
              min(float(v.mid()) for v in lam) if lam else None)
    else:
        print(q, l)

"""Radau IIA tableau with s stages, 40 digits, as text: s, then A row by row, then c. usage radau_coeffs.py s out"""
import sys
from mpmath import mp, mpf, polyroots, taylor, legendre, matrix, lu_solve, nstr, binomial
mp.dps = 80
s = int(sys.argv[1])
# nodes on [0,1]: zeros of P_s - P_{s-1} (shifted), includes 1
leg = lambda k: [(-1) ** (k + i) * binomial(k, i) * binomial(k + i, i) for i in range(k + 1)]     # ascending, shifted
a, b = leg(s), leg(s - 1) + [0]
co = [x - y for x, y in zip(a, b)]
c = sorted((x.real for x in polyroots(co[::-1], maxsteps=500, extraprec=400)))
V = matrix(s, s)
for q in range(s):
    for j in range(s): V[q, j] = c[j] ** q
with open(sys.argv[2], "w") as f:
    f.write(f"{s}\n")
    for i in range(s):
        row = lu_solve(V, matrix([c[i] ** (q + 1) / (q + 1) for q in range(s)]))
        f.write(" ".join(nstr(x, 45) for x in row) + "\n")
    f.write(" ".join(nstr(x, 45) for x in c) + "\n")

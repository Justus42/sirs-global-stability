"""Exact check of the four-site SIS example in arXiv 2610.29062v1 (Section 4).

Equilibrium, total mass, Routh first column: exact rationals. Eigenvalues: 60 digits.
Requires Python 3 and mpmath. Usage: python3 four_patch.py
"""
from fractions import Fraction as Q
import mpmath as mp
p, q, D = Q(1), Q(20000), 20562972
S = [Q(a, D) for a in (19800000, 700000, 20000, 40000)]
I = [Q(a, D) for a in (10, 965, 999, 998)]
b = [Q(3781803890001), Q(3785211, 193), Q(83996, 111), Q(410410479, 499)]
g = [Q(3781803890000), Q(96000, 193), Q(20000, 999), Q(400430000, 499)]
L = [[-1, 1, 0, 0], [1, -2, 1, 0], [0, 1, -2, 1], [0, 0, 1, -1]]
F = [b[i]*S[i]*I[i]/(S[i]+I[i]) - g[i]*I[i] for i in range(4)]
assert all(p*sum(L[i][j]*S[j] for j in range(4)) == F[i] for i in range(4))
assert all(q*sum(L[i][j]*I[j] for j in range(4)) == -F[i] for i in range(4))
assert sum(S)+sum(I) == 1 and all(b[i] > g[i] > 0 for i in range(4))
print("equilibrium exact, mass 1, beta > gamma > 0")
J = [[Q(0)]*8 for _ in range(8)]
for i in range(4):
    n = S[i]+I[i]; fs = b[i]*I[i]**2/n**2; fi = b[i]*S[i]**2/n**2 - g[i]
    for j in range(4):
        J[i][j] += p*L[i][j]; J[i+4][j+4] += q*L[i][j]
    J[i][i] -= fs; J[i][i+4] -= fi; J[i+4][i] += fs; J[i+4][i+4] += fi
# characteristic polynomial, Faddeev-LeVerrier, exact
n = 8; M = [[Q(int(i == j)) for j in range(n)] for i in range(n)]; c = [Q(1)]
for k in range(1, n+1):
    A = [[sum(J[i][l]*M[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
    ck = -sum(A[i][i] for i in range(n))/k; c.append(ck)
    M = [[A[i][j]+(ck if i == j else 0) for j in range(n)] for i in range(n)]
assert c[8] == 0
a = c[:8]; r = [[a[0], a[2], a[4], a[6]], [a[1], a[3], a[5], a[7]]]
for i in range(2, 8):
    u, v = r[i-2]+[Q(0)], r[i-1]+[Q(0)]
    r.append([(v[0]*u[j+1]-u[0]*v[j+1])/v[0] for j in range(3)]+[Q(0)])
print("Routh first column", [float(x[0]) for x in r])
mp.mp.dps = 60
for z in mp.polyroots([mp.mpf(x.numerator)/x.denominator for x in a], maxsteps=2000, extraprec=600):
    print(mp.nstr(z, 14))

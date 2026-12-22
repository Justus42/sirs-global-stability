"""Floating point.  (1) The four parameter sets on pp. 25-26 of the paper, equations (15): all nonzero equilibria,
with the sign of S.  (2) Example B with al = (1/100, 50) and Delta = (1/10, 1/10), equation (2) with e_ij."""
import sympy as sp

P = sp.symbols("P")
Q = lambda v: [sp.Rational(str(z)) for z in v]
CASES = {  # A, d, b, al, tau, xi, g ; Delta = 1/10 in cases 1, 3, 4 and (1/2, 1/10) in case 2
    1: ([880, 10], [.88, .5], [2, 2], [.9, .95], [1, 1], [.95, .95], [.75, .9], [.1, .1]),
    2: ([1, 1], [.1, .1], [2, 1], [.01, .95], [.1, .1], [.9, .95], [.75, .9], [.5, .1]),
    3: ([880, 10], [.88, .5], [2, 2], [.9, .95], [.1, .1], [.95, .95], [.75, .9], [.1, .1]),
    4: ([.88, .01], [.1, .1], [2, 2], [.9, .95], [.1, .1], [.9, .95], [.75, .9], [.1, .1]),
}
for k, case in CASES.items():
    A, d, b, al, t, xi, g, De = map(Q, case)
    r = [g[i] + d[i] + al[i] for i in (0, 1)]
    c = [1 + al[i] / d[i] + g[i] / (d[i] + xi[i]) for i in (0, 1)]
    I = [A[i] / d[i] * b[i] * t[i] * P / (r[i] + c[i] * b[i] * t[i] * P) for i in (0, 1)]
    N = [(A[i] - al[i] * I[i]) / d[i] for i in (0, 1)]
    H = sum((1 - De[i]) * b[i] * I[i] for i in (0, 1)) / P - sum(b[i] * N[i] for i in (0, 1))
    print(f"case {k}: largest possible I_1 with S_1 >= 0 is {sp.N(A[0] / d[0] / c[0], 6)}")
    for z in sp.Poly(sp.numer(sp.together(H)), P).nroots():
        I1, I2 = (sp.N(u.subs(P, z), 8) for u in I)
        S1, S2 = (sp.N(A[i] / d[i] - c[i] * v, 6) for i, v in enumerate((I1, I2)))
        print(f"   I = ({I1}, {I2}), S = ({S1}, {S2})")

import mpmath as mp
A, d, b, al, t, xi, g = [1, 7], [1, 1], [40, 40], [mp.mpf(1) / 100, 50], [mp.mpf(1) / 10, 1], [3, 3], [1, 1]
De = mp.mpf(1) / 10


def rhs(*u):
    S, I, R = u[:2], u[2:4], u[4:]
    N = [S[i] + I[i] + R[i] for i in (0, 1)]
    e = lambda i, j: (De if i == j else 0) + (1 - De) * b[j] * N[j] / sum(b[k] * N[k] for k in (0, 1))
    f = [b[i] * t[i] * sum(e(i, j) * I[j] / N[j] for j in (0, 1)) for i in (0, 1)]
    return ([A[i] - S[i] * f[i] - d[i] * S[i] + xi[i] * R[i] for i in (0, 1)]
            + [S[i] * f[i] - (g[i] + d[i] + al[i]) * I[i] for i in (0, 1)] + [g[i] * I[i] - (d[i] + xi[i]) * R[i] for i in (0, 1)])


N0 = [mp.mpf(A[i]) / d[i] for i in (0, 1)]
K = mp.matrix(2, 2)
for i in (0, 1):
    for j in (0, 1):
        K[i, j] = b[i] * t[i] * ((De if i == j else 0) + (1 - De) * b[j] * N0[j] / (b[0] * N0[0] + b[1] * N0[1])) / (g[j] + d[j] + al[j])
print("B with all al > 0, Delta = 1/10: R0 =", mp.nstr(max(abs(z) for z in mp.eig(K)[0]), 6))
for start in ([2 / 3, 26 / 33, 4 / 15, 4 / 33, 1 / 15, 1 / 33], [15 / 16, 273 / 80, 1 / 20, 7 / 100, 1 / 80, 7 / 400]):
    u = mp.findroot(rhs, start)
    ev = mp.eig(mp.matrix([[mp.diff(lambda *v: rhs(*v)[i], tuple(u), tuple(int(m == j) for m in range(6))) for j in range(6)] for i in range(6)]))[0]
    print("   equilibrium", [mp.nstr(z, 6) for z in u], "largest real part", mp.nstr(max(z.real for z in ev), 4))

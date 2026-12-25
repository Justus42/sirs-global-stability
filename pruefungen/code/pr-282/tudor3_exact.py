"""Exact check (fractions only): Tudor's model (2.4) with n = 3 groups and an unstable interior equilibrium.

Parameters: N_i = 1, rho_1 = rho_2 = 3, rho_3 = 0, mu_1 = mu_2 = 0, mu_3 = 3, eps = theta = phi = 0, gamma_i = g,
lambda_ij = c if j = 3 and 0 otherwise (separable: b_i = c, a = (0, 0, 1)). With mu > 0 and a_j > 0 small the
example persists, because everything checked is a strict inequality and the equilibrium is nondegenerate.
Method: characteristic polynomial by Faddeev-LeVerrier, number of roots with Re > 0 from the Routh table.
"""
from fractions import Fraction as Q


def matmul(A, B):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def charpoly(A):
    n = len(A); M = [[Q(i == j) for j in range(n)] for i in range(n)]; p = [Q(1)]
    for k in range(1, n + 1):
        AM = matmul(A, M); ck = -sum(AM[i][i] for i in range(n)) / k; p.append(ck)
        M = [[AM[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    assert all(x == 0 for r in M for x in r)          # Cayley-Hamilton
    return p


def routh(p):
    a, b = p[0::2], p[1::2]; b += [Q(0)] * (len(a) - len(b)); first = [a[0]]
    for _ in range(len(p) - 1):
        assert b[0] != 0
        first.append(b[0])
        c = [(b[0] * a[i + 1] - a[0] * b[i + 1]) / b[0] for i in range(len(a) - 1)] + [Q(0)]
        a, b = b, c
    return first, sum(x * y < 0 for x, y in zip(first, first[1:]))


def example(g, L, r=Q(3), n=3):
    g, L = Q(g), Q(L); S, I = [], []; s, i = Q(1), Q(0)
    for _ in range(n):
        s = r * s / (r + L); i = (r * i + L * s) / (r + g); S.append(s); I.append(i)
    c = L / I[-1]
    f = c * I[-1]
    for j in range(n):                                # the equations (2.4) hold exactly
        sp, ip = (S[j - 1], I[j - 1]) if j else (Q(1), Q(0))
        assert -f * S[j] + r * sp - r * S[j] == 0 and f * S[j] + r * ip - (r + g) * I[j] == 0
        assert S[j] > 0 and I[j] > 0 and S[j] + I[j] < 1
    J = [[Q(0)] * (2 * n) for _ in range(2 * n)]
    for j in range(n):
        J[j][j] = -(r + f); J[n + j][n + j] = -(r + g); J[n + j][j] = f
        if j:
            J[j][j - 1] = r; J[n + j][n + j - 1] = r
        J[j][2 * n - 1] -= c * S[j]; J[n + j][2 * n - 1] += c * S[j]
    A = [[(-(r + g) if i == j else Q(0)) + (r if j == i - 1 else 0) + (c if j == n - 1 else 0) for j in range(n)] for i in range(n)]
    return c, S, I, charpoly(J), charpoly(A)[-1] < 0


for g, L in [(160, 8), (100, 8), (40, 8), (10, 1)]:
    c, S, I, p, sa = example(g, L)
    first, k = routh(p)
    print(f"gamma={g}, force={L}: c={c} ({float(c):.4f}), S(A)>0: {sa}, S={[str(x) for x in S]}, I~{[round(float(x), 5) for x in I]},"
          f" sign changes in the Routh column (roots with Re>0): {k}, column~{[float(f'{x:.4g}') for x in first]}")

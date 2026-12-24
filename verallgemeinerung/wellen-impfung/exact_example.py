"""Exact example: moderate vaccination destabilises, strong vaccination stabilises again.  Rational arithmetic only.

Statement about the EQUILIBRIUM only.  One city, infectious period 1, protection in equal stages, the same after
infection and after vaccination.  Susceptibles are vaccinated at rate p.
Main example: R0 = 3, 16 stages of mean 13/4 (mean 52, coefficient of variation 1/4).
Second example: R0 = 2, 10 stages of mean 5 (mean 50); there starts.py finds waves even without vaccination.
Two routes: (a) characteristic polynomial from the function H of SATZ.md, (b) Jacobian of the differential
equations, characteristic polynomial by Faddeev-LeVerrier.  Roots in Re z > 0 are counted by the Routh array."""
from fractions import Fraction as Q
from math import comb

MAIN = 16, Q(13, 4), Q(3)
SECOND = 10, Q(5), Q(2)


def equilibrium(ex, p):
    K, TAU, R0 = ex
    T = K * TAU
    i = (1 - 1 / R0 - p * T / R0) / (1 + T)
    return 1 / R0, i, [TAU * (i + p / R0)] * K


def poly_H(ex, p):
    """(1 + tau z)^K H(z), highest degree first."""
    K, TAU, R0 = ex
    F = R0 * equilibrium(ex, p)[1]
    a = [comb(K, j) * TAU**j for j in range(K + 1)]     # (1 + tau z)^K
    b = a[1:] + [Q(0)]                                  # ((1 + tau z)^K - 1)/z
    c = [Q(0)] * (K + 2)
    for j in range(K + 1):
        c[j + 1] += a[j]
        c[j] += p * (a[j] - (j == 0)) + F * (a[j] + b[j])
    return c[::-1]


def poly_jacobian(ex, p):
    """States i, r_1..r_K; s = 1 - i - sum r."""
    K, TAU, R0 = ex
    s, i, r = equilibrium(ex, p)
    n = K + 1
    assert s > 0 and i > 0 and s + i + sum(r) == 1 and R0 * s == 1
    assert i + p * s == r[0] / TAU
    J = [[Q(0)] * n for _ in range(n)]
    J[0] = [R0 * s - 1 - R0 * i] + [-R0 * i] * K        # i' = R0 s i - i
    J[1] = [1 - p] + [-p] * K                           # r_1' = i + p s - r_1/tau
    J[1][1] -= 1 / TAU
    for m in range(2, n):
        J[m][m - 1], J[m][m] = 1 / TAU, -1 / TAU
    c, M = [Q(1)], [[Q(int(a == b)) for b in range(n)] for a in range(n)]
    for m in range(1, n + 1):                           # Faddeev-LeVerrier
        A = [[sum(J[a][l] * M[l][b] for l in range(n)) for b in range(n)] for a in range(n)]
        c.append(-sum(A[a][a] for a in range(n)) / m)
        M = [[A[a][b] + (c[-1] if a == b else 0) for b in range(n)] for a in range(n)]
    assert all(v == 0 for row in M for v in row)        # Cayley-Hamilton
    return c


def right_half_plane_roots(c):
    """Sign changes in the first column of the Routh array; fails on a zero pivot."""
    rows = [list(c[0::2]), list(c[1::2])]
    while len(rows) < len(c):
        a, b = rows[-2], rows[-1] + [Q(0)] * (len(rows[-2]) - len(rows[-1]))
        assert b[0] != 0
        rows.append([a[j + 1] - a[0] / b[0] * b[j + 1] for j in range(len(a) - 1)])
    first = [r[0] for r in rows]
    assert all(v != 0 for v in first)
    return sum((v > 0) != (w > 0) for v, w in zip(first, first[1:]))


if __name__ == "__main__":
    # controls of the root count: (z+1)(z+2)(z+3) and (z^2-z+1)(z+1)(z+2)
    assert right_half_plane_roots([Q(v) for v in (1, 6, 11, 6)]) == 0
    assert right_half_plane_roots([Q(v) for v in (1, 2, 0, 1, 2)]) == 2
    for name, ex, rates in (("main  ", MAIN, (Q(0), Q(1, 43), Q(1, 28))), ("second", SECOND, (Q(0), Q(1, 200), Q(9, 500)))):
        for p, want in zip(rates, (0, 2, 0)):
            a, b = poly_H(ex, p), poly_jacobian(ex, p)
            assert [v / a[0] for v in a] == b           # both routes give the same polynomial
            n = right_half_plane_roots(b)
            assert n == want
            print(name, "p =", p, "| infected share", equilibrium(ex, p)[1], "| roots in the right half-plane:", n)

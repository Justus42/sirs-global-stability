"""SIRS in a few cities, everybody moves at the same rates whatever their state. gamma = 1 (time unit: one mean illness).
P[i][j] = rate at which residents of i are replaced by people from j (population shares, rows of P sum to 0).
y* is prescribed by exact fractions; z*, x* and the contact matrix W follow exactly, so the equilibrium is exact.
Number of eigenvalues with positive real part: Routh scheme in fractions, and enclosures of all eigenvalues (Arb)."""
from fractions import Fraction as Q
from flint import fmpq, fmpq_mat, acb_mat, acb, arb, ctx
F = lambda q: fmpq(q.numerator, q.denominator)
B = lambda q: Q(int(q.p), int(q.q))
def solve(M, b):
    n = len(b); r = fmpq_mat(n, n, [F(e) for w in M for e in w]).solve(fmpq_mat(n, 1, [F(e) for e in b]))
    return [B(r[i, 0]) for i in range(n)]
def example(name, P, d, y, share, contact=Q(0)):
    """share[i][j]: part of the infections in city i that is caused by people staying in city j (rows sum to 1)."""
    n = len(y); R = range(n)
    assert all(sum(P[i]) == 0 for i in R) and all(P[i][j] >= 0 for i in R for j in R if i != j)
    z = solve([[(d if i == j else 0)-P[i][j] for j in R] for i in R], y)
    x = [1-a-b for a, b in zip(y, z)]
    J = [y[i]-sum(P[i][j]*y[j] for j in R) for i in R]
    W = [[J[i]*share[i][j]/(x[i]*y[j]) for j in R] for i in R]
    assert min(x+y+z) > 0 and min(e for r in W for e in r) >= 0
    f = [sum(W[i][j]*y[j] for j in R) for i in R]
    for i in R:                                                # equilibrium, exactly
        assert x[i]*f[i]-y[i]+sum(P[i][j]*y[j] for j in R) == 0 == y[i]-d*z[i]+sum(P[i][j]*z[j] for j in R)
    A = [[Q(0)]*(2*n) for _ in range(2*n)]                     # variables y, z; x = 1 - y - z
    for i in R:
        for j in R: A[i][j] += x[i]*W[i][j]+P[i][j]; A[n+i][n+j] += P[i][j]
        A[i][i] -= f[i]+1; A[i][n+i] -= f[i]; A[n+i][i] += 1; A[n+i][n+i] -= d
    p = fmpq_mat(2*n, 2*n, [F(e) for r in A for e in r]).charpoly()
    co = [p[k] for k in range(2*n, -1, -1)]; r1 = co[0::2]; r2 = co[1::2]; r2 += [fmpq(0)]*(len(r1)-len(r2)); col = [r1[0], r2[0]]
    for _ in range(2*n-1):
        r1, r2 = r2, [(r2[0]*r1[k+1]-r1[0]*r2[k+1])/r2[0] for k in range(len(r1)-1)]+[fmpq(0)]; col.append(r2[0])
    assert all(c != 0 for c in col); routh = sum((a > 0) != (c > 0) for a, c in zip(col, col[1:]))
    ctx.prec = 400
    ev = acb_mat(2*n, 2*n, [acb(arb(F(e))) for r in A for e in r]).eig(algorithm='rump')
    assert all(bool(e.real > 0) or bool(e.real < 0) for e in ev); arbc = sum(bool(e.real > 0) for e in ev)
    ctx.prec = 53; top = max(ev, key=lambda e: float(e.real.mid()))
    fl = lambda v: [float(f'{float(e):.5g}') for e in v]
    print(f"{name}\n   unstable eigenvalues: Routh {routh}, enclosures {arbc}; leading {float(top.real.mid()):.8f} +- {abs(float(top.imag.mid())):.8f} i")
    print("   W =", [fl(r) for r in W]); print("   x* =", fl(x), " y* =", fl(y), " z* =", fl(z))
    print("   W_ii (1 - z_i*) =", fl([W[i][i]*(1-z[i]) for i in R]), " (condition A of the theorem: all >= 1)")
    return W
def ring(m):                                                   # i gets its newcomers from i-1
    n = len(m); P = [[Q(0)]*n for _ in range(n)]
    for i in range(n): P[i][i] -= m[i]; P[i][i-1] += m[i]
    return P
I = lambda n: [[Q(int(i == j)) for j in range(n)] for i in range(n)]
if __name__ == '__main__':
    example('E1: 2 equal cities, symmetric movement, people staying in city 2 infect nobody',
            [[Q(-1, 400), Q(1, 400)], [Q(1, 400), Q(-1, 400)]], Q(1, 500), [Q(46, 10**6), Q(790, 10**6)], [[Q(1), Q(0)], [Q(1), Q(0)]])
    example('E1b: the same with a little infection from everywhere to everywhere',
            [[Q(-1, 400), Q(1, 400)], [Q(1, 400), Q(-1, 400)]], Q(1, 500), [Q(46, 10**6), Q(790, 10**6)], [[Q(99, 100), Q(1, 100)], [Q(99, 100), Q(1, 100)]])
    example('E1c: as E1b with rarer movement, mean stay 5 immunity durations (found by the reviewer, pruefungen/pr-227.md)',
            [[Q(-1, 2500), Q(1, 2500)], [Q(1, 2500), Q(-1, 2500)]], Q(1, 500), [Q(13, 10**6), Q(528, 10**6)], [[Q(99, 100), Q(1, 100)], [Q(99, 100), Q(1, 100)]])
    example('E2: 3 cities in a ring, infection only at home', ring([Q(1, 48), Q(1), Q(1, 156)]), Q(1, 500), [Q(47, 10**7), Q(82, 10**5), Q(22, 10**5)], I(3))
    example('E4: 3 cities in a ring, infection only at home, every city keeps the infection going by itself (W_ii > 1)', ring([Q(1, 31), Q(5), Q(1, 112)]), Q(1, 500), [Q(86, 10**6), Q(37, 10**4), Q(81, 10**5)], I(3))
    a, b, c, e = Q(22, 10**4), Q(3, 10**3), Q(31, 10**4), Q(6)
    example('E3: 3 cities in a line, balanced traffic, infection only at home, delta = 1/10000',
            [[-a, a, Q(0)], [b, -b-c, c], [Q(0), e, -e]], Q(1, 10**4), [Q(26, 10**8), Q(9, 10**8), Q(201, 10**7)], I(3))
    N, F1, F2 = [Q(715, 1000), Q(284, 1000), Q(12, 10**4)], Q(415, 10**5), Q(4, 1000)      # found by the reviewer (pruefungen/pr-217.md)
    example('E3b: as E3 with delta = 1/2500, city sizes proportional to 0.715 : 0.284 : 0.0012',
            [[-F1/N[0], F1/N[0], Q(0)], [F1/N[1], -(F1+F2)/N[1], F2/N[1]], [Q(0), F2/N[2], -F2/N[2]]], Q(1, 2500), [Q(76, 10**7), Q(242, 10**8), Q(167, 10**6)], I(3))
    example('control: ring of E2, equal prevalence in all cities', ring([Q(1, 48), Q(1), Q(1, 156)]), Q(1, 500), [Q(1, 1000)]*3, I(3))

"""Independent check of examples E1, E1b, E2, E3, E4 of pull request 217 (SIRS with movement between cities).

Written from the model equations in SATZ.md, section 1. The authors' program was not used, except for the
exact values of P, delta, y* and the pattern of W, which are given nowhere else.
Everything that decides a claim is done in Fractions (no floating point, no external polynomial library):
  1. admissibility, equilibrium in the original 3n equations, R0 > 1 (Collatz-Wielandt), descriptions
  2. the Jacobian by symbolic differentiation of the model in the coordinates (x, z), y = 1 - x - z
  3. characteristic polynomial (Faddeev-LeVerrier), number of roots with Re > 0 by a Sturm chain on the
     imaginary axis (Cauchy index)
  4. separately: a rational disc in Re > 0 which contains a root, by |root - r| <= N |p(r)/p'(r)|
"""
from fractions import Fraction as Q
import cmath, math
import numpy as np, sympy as sp

# ---------- exact helpers
def solve(A, b):
    n = len(A); M = [list(r) + [v] for r, v in zip(A, b)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0); M[c], M[p] = M[p], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0: M[r] = [a - M[r][c]*b for a, b in zip(M[r], M[c])]
    return [r[-1] for r in M]

def charpoly(A):                      # highest power first
    n = len(A); M = [[Q(0)]*n for _ in range(n)]; c = [Q(1)]
    for k in range(1, n + 1):
        M = [[sum(A[i][l]*M[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        c.append(-sum(A[i][l]*M[l][i] for i in range(n) for l in range(n)) / k)
    return c

def trim(p):
    while p and p[0] == 0: p = p[1:]
    return p

def rem(a, b):
    a = list(a)
    while len(a) >= len(b):
        f = a[0] / b[0]
        for i in range(len(b)): a[i] -= f*b[i]
        a = a[1:]
    return trim(a)

def right_half_plane(p):
    """number of roots with Re > 0 of a real polynomial of even degree without roots on the imaginary axis"""
    N = len(p) - 1; assert N % 2 == 0
    re, im = [Q(0)]*(N + 1), [Q(0)]*(N + 1)
    for k, c in enumerate(p):
        d = N - k                     # c * (i w)^d
        (re if d % 2 == 0 else im)[k] += c * (1 if d % 4 in (0, 1) else -1)
    chain = [trim(re), trim(im)]
    while len(chain[-1]) > 1:
        r = rem(chain[-2], chain[-1])
        assert r, 'common factor: roots on the axis or symmetric to it'
        s = abs(r[0]); chain.append([-v / s for v in r])
    def changes(sign):                # sign = +1 at +infinity, -1 at -infinity
        s = [(1 if q[0] > 0 else -1) * (sign if (len(q) - 1) % 2 else 1) for q in chain]
        return sum(a != b for a, b in zip(s, s[1:]))
    index = changes(-1) - changes(1)  # Cauchy index of Im/Re = (roots right) - (roots left)
    assert (N + index) % 2 == 0
    return (N + index)//2

def disc(p):
    """centre (re, im), and squared radius of a disc containing a root, centre near the rightmost root"""
    r = max(np.roots([float(c) for c in p]), key=lambda v: v.real)
    dp = [c*(len(p) - 1 - k) for k, c in enumerate(p[:-1])]
    z = (Q(r.real).limit_denominator(10**14), Q(abs(r.imag)).limit_denominator(10**14))
    def ev(q):
        a, b = Q(0), Q(0)
        for c in q: a, b = a*z[0] - b*z[1] + c, a*z[1] + b*z[0]
        return a*a + b*b
    return z, (len(p) - 1)**2 * ev(p) / ev(dp)

# control of the root counter with known roots
def poly(roots):
    p = [Q(1)]
    for a, b in roots:                # pairs a +- b i
        q = [Q(1), -2*Q(a), Q(a)**2 + Q(b)**2]; p2 = [Q(0)]*(len(p) + 2)
        for i, u in enumerate(p):
            for j, v in enumerate(q): p2[i + j] += u*v
        p = p2
    return p
assert [right_half_plane(poly(r)) for r in ([(-1, 2), (-3, 1)], [(1, 2), (-3, 1)], [(1, 2), (3, 1), (-1, 5)],
        [(Q(1, 1000), 2), (Q(-1, 999), 2), (-1, 7)], [(-1, 1)]*2, [(2, 1)]*3)] == [0, 2, 4, 2, 0, 6]

# ---------- model as in the text, differentiated symbolically
def jacobian(W, P, g, d, xe, ze):
    n = len(W); x = sp.symbols(f'x:{n}'); z = sp.symbols(f'z:{n}'); y = [1 - x[i] - z[i] for i in range(n)]
    R = lambda q: sp.Rational(q.numerator, q.denominator)
    rhs = []
    for i in range(n):
        f = sum(R(W[i][j])*y[j] for j in range(n))
        rhs.append(R(d[i])*z[i] - x[i]*f + sum(R(P[i][j])*x[j] for j in range(n)))
    for i in range(n):
        rhs.append(R(g[i])*y[i] - R(d[i])*z[i] + sum(R(P[i][j])*z[j] for j in range(n)))
    at = {**{x[i]: R(xe[i]) for i in range(n)}, **{z[i]: R(ze[i]) for i in range(n)}}
    return [[Q(int(v.p), int(v.q)) for v in (sp.diff(e, s).subs(at) for s in (*x, *z))] for e in rhs]

def irreducible(M):
    n = len(M); reach = [{j for j in range(n) if M[i][j] != 0} | {i} for i in range(n)]
    for _ in range(n): reach = [set().union(*(reach[j] for j in s)) for s in reach]
    return all(len(s) == n for s in reach)

def check(name, P, d, y, share, expect, W_text=None):
    n = len(y); R = range(n); g = [Q(1)]*n; d = [d]*n
    print('==', name)
    assert all(P[i][j] >= 0 for i in R for j in R if i != j) and all(sum(r) == 0 for r in P)
    N = solve([[P[i][j] for i in R] for j in range(n - 1)] + [[Q(1)]*n], [Q(0)]*(n - 1) + [Q(1)])
    assert all(v > 0 for v in N) and all(sum(N[i]*P[i][j] for i in R) == 0 for j in R)
    balanced = all(N[i]*P[i][j] == N[j]*P[j][i] for i in R for j in R)
    symmetric = all(P[i][j] == P[j][i] for i in R for j in R)
    print('   P admissible, irreducible:', irreducible(P), '| city sizes N =', [round(float(v), 5) for v in N],
          '| balanced N_i P_ij = N_j P_ji:', balanced, '| P symmetric:', symmetric)
    print('   mean stay 1/m =', [round(float(-1/P[i][i]), 3) for i in R], ' 1/delta =', 1/d[0])
    z = solve([[(d[i] if i == j else 0) - P[i][j] for j in R] for i in R], [g[i]*y[i] for i in R])
    x = [1 - y[i] - z[i] for i in R]
    f = [(g[i]*y[i] - sum(P[i][j]*y[j] for j in R)) / x[i] for i in R]
    W = [[f[i]*share[i][j]/y[j] for j in R] for i in R]
    assert all(v > 0 for v in x + y + z) and all(v >= 0 for r in W for v in r)
    assert irreducible([[W[i][j] + P[i][j]*(i != j) for j in R] for i in R])
    F = [sum(W[i][j]*y[j] for j in R) for i in R]; mv = lambda v, i: sum(P[i][j]*v[j] for j in R)
    assert all(d[i]*z[i] - x[i]*F[i] + mv(x, i) == 0 and x[i]*F[i] - g[i]*y[i] + mv(y, i) == 0
               and g[i]*y[i] - d[i]*z[i] + mv(z, i) == 0 for i in R)
    print('   equilibrium of the full 3n equations: exact, all x, y, z > 0 | W =',
          [[float(f'{float(v):.5g}') for v in r] for r in W])
    # R0 > 1: B = diag(g) - P has B^-1 >= 0; W y* - B y* = (1/x* - 1) x* f >= 0 and not 0, W + P irreducible
    gap = [F[i] - (g[i]*y[i] - mv(y, i)) for i in R]; assert all(v > 0 for v in gap)
    # quotients (B^-1 W y)_i / y_i bound R0 from below (Collatz-Wielandt)
    B = [[(g[i] if i == j else 0) - P[i][j] for j in R] for i in R]; q = solve(B, F)
    low = min(q[i]/y[i] for i in R); assert low > 1
    Wf, Bf = (np.array([[float(v) for v in r] for r in M]) for M in (W, B))
    print(f'   R0 > 1 exact: R0 >= {float(low):.6f}; numerically R0 = {max(abs(np.linalg.eigvals(np.linalg.solve(Bf, Wf)))):.4f}',
          '| own R of each city W_ii/gamma =', [round(float(W[i][i]), 4) for i in R], 'all > 1:', all(W[i][i] > 1 for i in R))
    print('   infection only at home:', all(W[i][j] == 0 for i in R for j in R if i != j),
          '| W_ii(1 - z*) =', [round(float(W[i][i]*(1 - z[i])), 4) for i in R], '(condition A: all >= 1)')
    own = [x[i]*W[i][i]*y[i] for i in R]; inc = [sum(P[i][j]*y[j] for j in R if j != i) for i in R]
    oth = [x[i]*F[i] - own[i] for i in R]
    print('   share of new cases in a city that was infected in the city by its own people:',
          [round(float(own[i]/(own[i] + inc[i] + oth[i])), 4) for i in R])
    p = charpoly(jacobian(W, P, g, d, x, z)); k = right_half_plane(p); c, r2 = disc(p)
    inside = c[0] > 0 and r2 < c[0]**2
    print(f'   eigenvalues with Re > 0 (exact Sturm count): {k} of {2*n} | rightmost {float(c[0]):.8f} +- {float(c[1]):.8f} i,',
          f'root within {math.sqrt(float(r2)):.1e} (exact bound), disc in Re > 0: {inside}')
    assert k == expect and (expect == 0 or inside)
    return W

I = lambda n: [[Q(i == j) for j in range(n)] for i in range(n)]
def ring(m):                          # city i receives from city i-1; stream equal everywhere
    n = len(m); return [[-m[i] if i == j else m[i] if j == (i - 1) % n else Q(0) for j in range(n)] for i in range(n)]

if __name__ == '__main__':
    s = Q(1, 400); two = [[-s, s], [s, -s]]; u = Q(1, 10**6)
    check('E1', two, Q(1, 500), [46*u, 790*u], [[Q(1), Q(0)]]*2, 2)
    check('E1b', two, Q(1, 500), [46*u, 790*u], [[Q(99, 100), Q(1, 100)]]*2, 2)
    check('E2', ring([Q(1, 48), Q(1), Q(1, 156)]), Q(1, 500), [Q(47, 10**7), 820*u, 220*u], I(3), 2)
    check('E4', ring([Q(1, 31), Q(5), Q(1, 112)]), Q(1, 500), [86*u, 3700*u, 810*u], I(3), 2)
    line = [[Q(-22, 10**4), Q(22, 10**4), Q(0)], [Q(3, 10**3), Q(-61, 10**4), Q(31, 10**4)], [Q(0), Q(6), Q(-6)]]
    check('E3', line, Q(1, 10**4), [Q(26, 10**8), Q(9, 10**8), Q(201, 10**7)], I(3), 2)
    check('control: ring of E2 with equal prevalence', ring([Q(1, 48), Q(1), Q(1, 156)]), Q(1, 500), [1000*u]*3, I(3), 0)
    check('control: ring of E4 with equal prevalence', ring([Q(1, 31), Q(5), Q(1, 112)]), Q(1, 500), [1000*u]*3, I(3), 0)

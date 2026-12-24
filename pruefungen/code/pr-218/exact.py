"""Exact check (rational numbers only) of everything Theorems 2 and 4 of PR 218 need for the three-city example.

The Jacobian comes from differentiating the written-out equations, not from a formula.
"""
import sympy as sp

R = sp.Rational
W = sp.Matrix([[3, 1, 1], [0, 2, 4], [3, 0, 1]])
M = sp.Matrix([[2, 6, 0], [0, 5, 2], [1, 0, 0]])
gam, dl = R(1), R(1, 100)
u, v, p, q = (sp.symbols(f'{k}1:4') for k in 'uvpq')
S = [*u, *v, *p, *q]
x = [1 - u[i] - v[i] - p[i] - q[i] for i in range(3)]
F = sp.Matrix([x[i] * sum(W[i, j] * u[j] for j in range(3)) - gam * u[i] for i in range(3)]
              + [x[i] * sum(M[i, j] * v[j] for j in range(3)) - gam * v[i] for i in range(3)]
              + [gam * u[i] - dl * p[i] for i in range(3)] + [gam * v[i] - dl * q[i] for i in range(3)])

# (V): irreducible = a path of length 1, 2 or 3 between any two cities
for name, A in (('W', W), ('M', M)):
    print(name, 'nonnegative, irreducible:', min(A) >= 0 and min(A + A**2 + A**3) > 0)

# the equilibrium with both variants and its Jacobian
c = [R(k, 1212) for k in (4, 6, 6, 6, 4, 2)]
c += [100 * k for k in c]
at = dict(zip(S, c))
print('field at c is zero:', all(e == 0 for e in F.subs(at)), ' x =', [e.subs(at) for e in x])
J = F.jacobian(S).subs(at)


def right_of(J, s):
    """number of eigenvalues with real part > s (Routh, exact); None if the first column has a zero"""
    z = sp.Symbol('z')
    a = sp.Poly((J - s * sp.eye(J.rows)).charpoly(z).as_expr(), z).all_coeffs()
    r0, r1 = a[0::2], a[1::2]
    r1 += [R(0)] * (len(r0) - len(r1))
    col = [r0[0]]
    for _ in range(J.rows):
        if r1[0] == 0:
            return None
        col.append(r1[0])
        r0, r1 = r1, [(r1[0] * r0[k + 1] - r0[0] * r1[k + 1]) / r1[0] for k in range(len(r0) - 1)] + [R(0)]
    return sum(1 for a, b in zip(col, col[1:]) if a * b < 0)


print('eigenvalues of J with real part > 0:', right_of(J, R(0)), ' > 1/500:', right_of(J, R(1, 500)),
      ' > 1/200:', right_of(J, R(1, 200)))

# one variant alone: U = 101 u solves U = AU / (1 + AU); enclose U between a strict lower and upper solution
def enclose(A):
    G = lambda U: [f / (1 + f) for f in A * sp.Matrix(U)]
    U = [R(1)] * 3
    for _ in range(60):
        U = [R(round(t * 10**7), 10**7) for t in G(U)]
    lo, hi = [t - R(1, 10**5) * t for t in U], [t + R(1, 10**5) * t for t in U]
    assert all(a > b > 0 for a, b in zip(G(lo), lo)) and all(a < b < 1 for a, b in zip(G(hi), hi))
    return lo, hi


def beats(A, x_low, bound):
    """a positive z with diag(x_low) A z >= bound z in every row proves spectral radius >= bound"""
    B = sp.diag(*x_low) * A
    z = sp.ones(3, 1)
    for _ in range(80):
        z = B * z
        z = (z / max(z)).applyfunc(lambda t: R(round(t * 10**6), 10**6))
    return min(z) > 0 and all(a >= bound * b for a, b in zip(B * z, z))


one = [R(1)] * 3
print('R1 > 4.8:', beats(W, one, R(48, 10)), ' R2 > 5.5:', beats(M, one, R(55, 10)))
lo1, hi1 = enclose(W)
lo2, hi2 = enclose(M)
print('I2 > 1.034:', beats(M, [1 - t for t in hi1], R(1034, 1000)),
      ' I1 > 1.085:', beats(W, [1 - t for t in hi2], R(1085, 1000)))
print('control, I2 > 1.036 must fail:', beats(M, [1 - t for t in hi1], R(1036, 1000)))

# uniqueness: x fixes det(1 - xW) = det(1 - xM) = 0 and 1 - x in the span of the two kernel vectors
X = sp.symbols('x1:4')
KW, KM = sp.eye(3) - sp.diag(*X) * W, sp.eye(3) - sp.diag(*X) * M
# kernel vectors, by hand from rows 1, 3 of W (u2 := free) and rows 1, 3 of M
a, b = KW.row(0).cross(KW.row(2)), KM.row(0).cross(KM.row(2))
P = [sp.expand(KW.det()), sp.expand(KM.det()),
     sp.expand(sp.Matrix([a, b, sp.Matrix([[1 - t for t in X]])]).det())]
G = sp.groebner(P, X[0], X[1], X[2], order='lex')
last = sp.factor_list(G.exprs[-1])
print('degrees of the factors of the eliminant in x3:', [sp.degree(f, X[2]) for f, _ in last[1]])
lin = [g for g in G.exprs if sp.degree(g, X[1]) == 1 and not g.has(X[0])][0]        # x2 = rational function of x3
for f, _ in last[1]:
    for iv, _ in sp.Poly(f, X[2]).intervals(eps=R(1, 10**30)):
        lo, hi = iv
        if hi <= 0 or lo >= 1:
            continue
        if lo == hi:
            at3 = sp.groebner([g.subs(X[2], lo) for g in G.exprs], X[0], X[1], order='lex')
            print('x3 =', lo, ' remaining equations for x1, x2:', at3.exprs)
            xs = {X[0]: R(1, 6), X[1]: R(1, 6), X[2]: R(1, 3)}
            print('   kernel vectors at (1/6, 1/6, 1/3):', list(a.subs(xs)), list(b.subs(xs)),
                  ' ranks', KW.subs(xs).rank(), KM.subs(xs).rank())
        else:                       # interval arithmetic with rational end points
            num, den = -lin.subs(X[1], 0), sp.expand(lin.coeff(X[1], 1))
            def ival(e):
                L = H = R(0)
                for (k,), co in sp.Poly(e, X[2]).terms():
                    s, t = sorted((co * lo**k, co * hi**k))
                    L, H = L + s, H + t
                return L, H
            (n0, n1), (d0, d1) = ival(num), ival(den)
            assert d0 * d1 > 0
            ends = [n / d for n in (n0, n1) for d in (d0, d1)]
            print('x3 in', sp.N(lo, 15), ' gives x2 in', [sp.N(min(ends), 12), sp.N(max(ends), 12)],
                  ' outside [0,1]:', min(ends) > 1 or max(ends) < 0)

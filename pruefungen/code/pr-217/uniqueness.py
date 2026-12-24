"""Is the unstable equilibrium in E1, E1b, E2, E4, E3 the only one with infection? Exact elimination.

z and x are linear in y, so the equilibria are the solutions of n quadratic equations in y. A Groebner basis over
the rationals gives a univariate polynomial; its real roots are isolated exactly (sympy).
"""
import sympy as sp
from fractions import Fraction as Q
from examples_exact import solve, ring

def run(name, P, d, ys, share):
    n = len(ys); R = range(n); S = lambda q: sp.Rational(q.numerator, q.denominator)
    z = solve([[(d if i == j else 0) - P[i][j] for j in R] for i in R], ys)
    x = [1 - ys[i] - z[i] for i in R]
    f = [(ys[i] - sum(P[i][j]*ys[j] for j in R))/x[i] for i in R]
    Y = sp.symbols(f'v:{n}')                              # v_i = y_i / y_i*, all equal 1 at the known equilibrium
    inv = [solve([[(d if i == j else 0) - P[i][j] for j in R] for i in R], [Q(int(i == k)) for i in R]) for k in R]
    zz = [sum(S(inv[k][i]*ys[k])*Y[k] for k in R) for i in R]
    eqs = [sp.expand((1 - S(ys[i])*Y[i] - zz[i])*S(f[i])*sum(S(share[i][j])*Y[j] for j in R)
                     - S(ys[i])*Y[i] + sum(S(P[i][j]*ys[j])*Y[j] for j in R)) for i in R]
    assert all(e.subs({v: 1 for v in Y}) == 0 for e in eqs)
    G = sp.groebner(eqs, *Y, order='lex', domain=sp.QQ)
    last = sp.Poly(G.exprs[-1], Y[-1], domain=sp.QQ)
    roots = last.real_roots(); out = []
    lin = [sp.Poly(g, *Y) for g in G.exprs]
    print(name, '| univariate degree', last.degree(), '| real roots:', [sp.N(r, 8) for r in roots])
    pos = 0
    for r in roots:
        sol = {Y[-1]: sp.N(r, 60)}
        for v in reversed(Y[:-1]):
            g = next(g for g in G.exprs if v in g.free_symbols and sp.degree(g, v) == 1 and g.free_symbols <= {v, Y[-1]})
            sol[v] = sp.solve(g.subs(Y[-1], sol[Y[-1]]), v)[0]
        vals = [sol[v] for v in Y]; pos += all(v > sp.Float('1e-40') for v in vals)
        print('    v =', [sp.N(v, 6) for v in vals])
    print('    equilibria with y > 0 everywhere:', pos)

I = lambda n: [[Q(i == j) for j in range(n)] for i in range(n)]
u = Q(1, 10**6); s = Q(1, 400); two = [[-s, s], [s, -s]]
run('E1', two, Q(1, 500), [46*u, 790*u], [[Q(1), Q(0)]]*2)
run('E1b', two, Q(1, 500), [46*u, 790*u], [[Q(99, 100), Q(1, 100)]]*2)
run('E2', ring([Q(1, 48), Q(1), Q(1, 156)]), Q(1, 500), [Q(47, 10**7), 820*u, 220*u], I(3))
run('E4', ring([Q(1, 31), Q(5), Q(1, 112)]), Q(1, 500), [86*u, 3700*u, 810*u], I(3))
line = [[Q(-22, 10**4), Q(22, 10**4), Q(0)], [Q(3, 10**3), Q(-61, 10**4), Q(31, 10**4)], [Q(0), Q(6), Q(-6)]]
run('E3', line, Q(1, 10**4), [Q(26, 10**8), Q(9, 10**8), Q(201, 10**7)], I(3))
from shorter_immunity import line as balanced_line
run('B2500 (E3b)', balanced_line(['0.715', '0.284', '0.0012'], '0.00415', '0.004'), Q(1, 2500), [Q('7.6e-6'), Q('2.42e-6'), Q('1.67e-4')], I(3))
s = Q(1, 2500)
run('E1c', [[-s, s], [s, -s]], Q(1, 500), [13*u, 528*u], [[Q(99, 100), Q(1, 100)]]*2)

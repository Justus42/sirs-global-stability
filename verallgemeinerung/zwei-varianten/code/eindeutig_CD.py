"""Exact (sympy): the coexistence equilibrium of C and of D is the only one.
Coexistence: (diag(x)W-1)U=0, (diag(x)M-1)V=0, U,V>0, U+V=1-x. For irreducible W, M the kernels are spanned by a column
of the adjugate, so x satisfies det=0, det=0 and (3 cities) det[U,V,1-x]=0."""
import sympy as sp
x1, x2, x3 = sp.symbols('x1 x2 x3'); R = sp.Rational
W = sp.Matrix([[R('2.994'), R('0.018')], [R('0.01'), R('1.47')]]); M = sp.Matrix([[0, R('5.4')], [R('0.002'), R('1.4964')]]); X = sp.diag(x1, x2)
print('C: all solutions of the two determinant equations:', sp.solve([(X*W-sp.eye(2)).det(), (X*M-sp.eye(2)).det()], [x1, x2], dict=True), '-> only one has 0<x<1')
W = sp.Matrix([[3, 1, 1], [0, 2, 4], [3, 0, 1]]); M = sp.Matrix([[2, 6, 0], [0, 5, 2], [1, 0, 0]]); X = sp.diag(x1, x2, x3); I = sp.eye(3)
U = (X*W-I).adjugate()[:, 0]; V = (X*M-I).adjugate()[:, 0]
eqs = [sp.expand((X*W-I).det()), sp.expand((X*M-I).det()), sp.expand(sp.Matrix.hstack(U, V, sp.ones(3, 1)-sp.Matrix([x1, x2, x3])).det())]
G = sp.groebner(eqs, x1, x2, x3, order='lex'); last = sp.factor(G.exprs[-1]); print('D: x3 satisfies', last, '= 0')
print('D: x3 = 1/3 gives', sp.solve([e.subs(x3, R(1, 3)) for e in eqs], [x1, x2], dict=True))
g = next(sp.Poly(f, x3) for f, _ in sp.factor_list(G.exprs[-1])[1] if sp.degree(f, x3) == 8); print('D: other roots in (0,1):', g.count_roots(0, 1))
(lo, hi), = [r[0] for r in g.intervals(eps=R(1, 10**8)) if r[0][0] > 0]
h = next(e for e in G.exprs if e.has(x2) and not e.has(x1) and sp.degree(e, x2) == 1); a, b = sp.Poly(h, x2).all_coeffs()
# h = a(x3)*x2 + b(x3) = 0. Exact (Sturm): neither a nor -b-a = a*(x2-1) has a root on [lo, hi], and x2 > 1 at lo, so x2 > 1 on all of it.
a, top = sp.Poly(a, x3), sp.Poly(-b-a, x3); assert a.count_roots(lo, hi) == 0 and top.count_roots(lo, hi) == 0 and top.eval(lo)/a.eval(lo) > 0
print('D: there x3 is in', (float(lo), float(hi)), 'and x2 > 1 on this whole interval (exact), so not admissible; x2 is about', float(top.eval(lo)/a.eval(lo)+1))

"""Uniqueness of the equilibrium with both variants (exact, sympy).

At such an equilibrium x>0 (x_i=0 forces u_i=v_i=0, hence x_i=1), so by
irreducibility u and v are positive. Put s_i = 1-x_i = (1+T)(u_i+v_i). Then
  det(I-XW)=0, det(I-XM)=0, 1-x = a*phi(x)+b*psi(x), a,b>0,
with phi, psi the Perron vectors (kernels) of I-XW, I-XM. T drops out.
Conversely each such x gives exactly one equilibrium.
"""
import sympy as sp
from exact import EX

def kernel(A, xs):
    """cofactors along the first row of I-XA: spans the kernel if the rank is n-1"""
    n = len(xs); B = sp.eye(n)-sp.diag(*xs)*A
    return B.det(), [B.cofactor(0, j) for j in range(n)]

for name, e in EX.items():
    W, M = (sp.Matrix([[sp.Rational(a) for a in r] for r in e[k]]) for k in 'WM')
    n = W.shape[0]; xs = sp.symbols('x1:%d' % (n+1))
    f, phi = kernel(W, xs); g, psi = kernel(M, xs)
    eq = [f, g]
    if n == 3: eq.append(sp.Matrix([[1-x for x in xs], phi, psi]).det())
    G = sp.groebner([sp.expand(p) for p in eq], *xs, order='lex')
    print('===', name, 'basis size', len(G.exprs), 'zero-dimensional', G.is_zero_dimensional)
    last = [p for p in G.exprs if p.free_symbols == {xs[-1]}]
    fac = sp.factor_list(last[0])[1]
    print('eliminant factors:', [(str(p) if sp.degree(p) < 4 else 'degree %d' % sp.degree(p), m) for p, m in fac])
    sols = []
    for p, _ in fac:
        for r in sp.Poly(p, xs[-1]).real_roots():
            if 0 < r < 1: sols.append((p, r))
    print('candidate', xs[-1], ':', [(str(r) if r.is_Rational else sp.N(r, 12)) for _, r in sols])
    for p, r in sols:
        H = sp.groebner(list(G.exprs)+[p], *xs, order='lex')
        print('  factor', sp.degree(p), 'root', sp.N(r, 15), 'basis:', [str(h) if len(str(h)) < 200 else 'LM '+str(sp.LM(h, *xs)) for h in H.exprs])
    if name == 'D':
        # discard the irrational candidate: x1 or x2 outside (0,1), by isolating intervals
        P = sp.Poly(sols[-1][0], xs[-1]) if sp.degree(sols[-1][0]) > 1 else sp.Poly(sols[0][0], xs[-1])
        for (a, b), m in P.intervals(eps=sp.Rational(1, 10**30)):
            if not (b > 0 and a < 1): continue
            H = sp.groebner(list(G.exprs)+[P.as_expr()], *xs, order='lex')
            for h, y in ((H.exprs[0], xs[0]), (H.exprs[1], xs[1])):
                val = sp.Poly(sp.solve(h, y)[0], xs[-1])
                lo = hi = sp.Integer(0)          # interval evaluation, x3 in [a,b], 0<a
                for (k,), c in val.terms():
                    lo += c*(a**k if c > 0 else b**k); hi += c*(b**k if c > 0 else a**k)
                print('  irrational candidate:', y, 'in [%s, %s]' % (sp.N(lo, 12), sp.N(hi, 12)), 'inside (0,1) possible:', bool(hi > 0 and lo < 1))

"""Independent exact check of the counterexamples, straight from system (2) of
Li, Wang, Jin, Yan, Zhao (J. Appl. Math. Comput. 72 (2026) 212), written
without looking at the author's programs.

* right-hand side: S, I, R with the full mixing function e_ij(N) of page 6
* R0: spectral radius of F V^-1 with F = dF_i/dI_j differentiated from the model
* all equilibria: Groebner basis of the equilibrium equations in (I_1..I_n)
  (no use of the scalar function H of the reviewed text), real roots isolated
  exactly, every root checked for S, I, R > 0
* number of eigenvalues right/left of the imaginary axis: inertia of the
  Hermite form of the characteristic polynomial (no Routh table)
"""
import sys
import sympy as sp
from sympy import Rational as Q

def model(p, Delta=None):
    n = len(p["A"])
    p = {k: [sp.sympify(v) for v in w] for k, w in p.items()}
    assert not any(v.has(sp.Float) for w in p.values() for v in w)
    S = sp.symbols(f"S1:{n+1}"); I = sp.symbols(f"I1:{n+1}"); R = sp.symbols(f"R1:{n+1}")
    D = Delta or [0]*n
    N = [S[i]+I[i]+R[i] for i in range(n)]
    den = sum((1-D[k])*p["b"][k]*N[k] for k in range(n))
    e = [[(D[i] if i == j else 0) + (1-D[i])*(1-D[j])*p["b"][j]*N[j]/den
          for j in range(n)] for i in range(n)]
    inc = [p["b"][i]*p["t"][i]*S[i]*sum(e[i][j]*I[j]/N[j] for j in range(n)) for i in range(n)]
    out = [(p["g"][i]+p["d"][i]+p["a"][i])*I[i] for i in range(n)]
    f = [p["A"][i]-inc[i]-p["d"][i]*S[i]+p["x"][i]*R[i] for i in range(n)] \
        + [inc[i]-out[i] for i in range(n)] \
        + [p["g"][i]*I[i]-(p["d"][i]+p["x"][i])*R[i] for i in range(n)]
    return S, I, R, inc, out, f

def r0(p, Delta=None):
    n = len(p["A"]); S, I, R, inc, out, f = model(p, Delta)
    E0 = {**{S[i]: Q(p["A"][i])/p["d"][i] for i in range(n)}, **{v: 0 for v in I+R}}
    F = sp.Matrix(n, n, lambda i, j: sp.diff(inc[i], I[j]).subs(E0))
    V = sp.Matrix(n, n, lambda i, j: sp.diff(out[i], I[j]))
    lam = sp.symbols("lam")
    cp = sp.factor((F*V.inv()).charpoly(lam).as_expr())
    return sorted(sp.Poly(cp, lam).all_roots() if n > 1 and not Delta else sp.Poly(cp, lam).nroots(), key=lambda z: abs(z))[-1]

def inertia(cp):
    """(right, left, ok) for a real polynomial with leading coefficient 1.
    Hermite form of p at the imaginary axis: B(x,y)=(p(x)p(y)-p(-x)p(-y))/(x+y).
    B nonsingular <=> no roots symmetric about 0 (in particular none on the
    axis); then positive index = number of roots in Re<0."""
    assert not any(sp.sympify(v).has(sp.Float) for v in cp)
    c = [Q(v) for v in cp]; n = len(c)-1
    a = c[::-1]                       # a[k] coefficient of x^k
    # numerator matrix M[i][j] of x^i y^j
    M = [[a[i]*a[j]*(1-(-1)**(i+j)) for j in range(n+1)] for i in range(n+1)]
    B = [[Q(0)]*n for _ in range(n)]
    # (x+y) B = M  ->  B[i-1][j] + B[i][j-1] = M[i][j]
    for i in range(n):
        for j in range(n):
            # M[i][j+1] = B[i-1][j+1] + B[i][j]
            up = B[i-1][j+1] if i > 0 and j+1 < n else 0
            B[i][j] = M[i][j+1]-up
    B = sp.Matrix(B); assert B == B.T
    if B.det() == 0: return None
    # leading principal minors (Jacobi); fall back on Sturm of the charpoly
    x = sp.symbols("x"); q = sp.Poly(B.charpoly(x).as_expr(), x)
    pos = q.count_roots(0, None)      # all roots real, none is zero
    # count multiplicities via square-free parts
    pos = sum(m*sp.Poly(g, x).count_roots(0, None) for g, m in q.sqf_list()[1])
    return n-pos, pos

def charpoly_at(p, pt, Delta=None):
    S, I, R, inc, out, f = model(p, Delta); X = S+I+R; sub = dict(zip(X, pt))
    assert all(sp.nsimplify(sp.together(g.subs(sub))) == 0 for g in f), "not an equilibrium"
    J = sp.Matrix(len(X), len(X), lambda i, j: sp.diff(f[i], X[j]).subs(sub))
    lam = sp.symbols("lam")
    return J.charpoly(lam).all_coeffs(), J

def equilibria(p, Delta=None):
    """All equilibria with some I>0, S,R,N>=0, by elimination."""
    p = {k: [sp.sympify(v) for v in w] for k, w in p.items()}
    n = len(p["A"]); S, I, R, inc, out, f = model(p, Delta)
    sub = {}
    for i in range(n):
        Ri = p["g"][i]*I[i]/(p["d"][i]+p["x"][i])
        # S'+I'+R'=0: A = d(S+I+R)+a I
        sub[R[i]] = Ri
        sub[S[i]] = (p["A"][i]-p["a"][i]*I[i])/p["d"][i]-I[i]-Ri
    eqs = [sp.numer(sp.together((inc[i]-out[i]).subs(sub, simultaneous=True))) for i in range(n)]
    z = sp.symbols("z")
    # saturate at I_1 != 0 (with any infection present every I_i>0) and at
    # sum b_k N_k != 0 (a spurious component created by clearing denominators)
    den = sum(p["b"][k]*(1-(Delta or [0]*n)[k])*(S[k]+I[k]+R[k]) for k in range(n)).subs(sub, simultaneous=True)
    G = sp.groebner(eqs+[1-z*I[0]*den], z, *I[1:], I[0], order="lex", domain="QQ")
    last = [g for g in G.exprs if g.free_symbols <= {I[0]}]
    P = sp.Poly(last[0], I[0])
    res = []
    for r in sp.real_roots(P):
        if not r > 0: continue
        vals = {I[0]: r}
        for v in I[1:]:
            lin = [g for g in G.exprs if v in g.free_symbols and g.free_symbols <= {v, I[0]} and sp.degree(g, v) == 1]
            assert lin, "not in shape position"
            vals[v] = sp.solve(lin[0].subs(I[0], r), v)[0]
        pt = [sub[s].subs(vals) for s in S]+[vals[v] for v in I]+[sub[s].subs(vals) for s in R]
        if all(sp.N(v, 40) > 0 for v in pt): res.append([sp.nsimplify(v) for v in pt])
        else: res.append(("inadmissible", [sp.N(v, 6) for v in pt]))
    assert P.domain.is_Exact
    return P, res

def exact(p):
    return {k: [sp.sympify(v) for v in w] for k, w in p.items()}

EX = {
 "W":  dict(A=[1,80], d=[1,10], g=[5,5], x=[4,4], a=[20,500], b=[400,400], t=[Q(13,40),1]),
 "W'": dict(A=[19511,117039], d=[1,1], g=[1,50], x=[2,1], a=[200,2000], b=[1500,1500], t=[Q(2,5),1]),
 "B":  dict(A=[1,7], d=[1,1], g=[1,1], x=[3,3], a=[0,50], b=[40,40], t=[Q(1,10),1]),
 "T":  dict(A=[1023,2332,195], d=[1,1,1], g=[2,5,100], x=[1,4,1], a=[0,50,0], b=[202]*3, t=[Q(3,101),Q(14,101),1]),
}
EX = {k: exact(p) for k, p in EX.items()}

if __name__ == "__main__":
    # control of inertia(): polynomials with known roots
    x = sp.symbols("x")
    for roots, want in [([1,2,-3],(2,1)), ([-1,-2,-3,-4],(0,4)), ([1+sp.I,1-sp.I,-2,-5],(2,2))]:
        cp = sp.Poly(sp.expand(sp.prod([x-r for r in roots])), x).all_coeffs()
        assert inertia(cp) == want
    assert inertia([1,1,1,1]) is None   # roots +-i, -1
    print("inertia control ok")
    for name, p in EX.items():
        rr = r0(p); print(f"\n{name}: R0 = {rr} ~ {sp.N(rr,8)}")
        P, eq = equilibria(p)
        print("  eliminant in I1:", sp.factor(P.as_expr()))
        n = len(p["A"])
        E0 = [Q(p["A"][i])/p["d"][i] for i in range(n)]+[0]*(2*n)
        cp, J = charpoly_at(p, E0); print("  disease-free: (right,left) =", inertia(cp))
        for e in eq:
            if e[0] == "inadmissible": print("  inadmissible root", e[1]); continue
            cp, J = charpoly_at(p, e)
            gam = all(e[i]+e[n+i]+e[2*n+i] <= Q(p["A"][i])/p["d"][i] for i in range(n))
            ev = sorted((complex(z) for z in sp.Poly(cp, x).nroots(n=30, maxsteps=500)), key=lambda z: -z.real)
            print("  equilibrium", e, "in Gamma:", gam, "(right,left) =", inertia(cp), "leading:", [f"{z:.4g}" for z in ev[:3]])

"""(1) Example B with every alpha_i > 0 and every Delta_i > 0, so that not even a
boundary value of the paper's parameter range is used.
(2) The paper's own parameter sets 1, 3 and 4 on pages 25-26, where it reports
endemic equilibria for R0^p < 1: are those roots admissible states?
(3) Hopf point of the family through W."""
import sympy as sp
from sympy import Rational as Q
from counterexamples import model, r0, equilibria, inertia, EX, exact, exact

print("(1) B with alpha = (1/100, 50), Delta = (1/10, 1/10) and (1/50, 1/50)")
for De in ([Q(1,50)]*2, [Q(1,10)]*2):
    p = dict(EX["B"]); p["a"] = [Q(1,100), sp.Integer(50)]
    print(" Delta", De, "R0 ~", sp.N(r0(p, De), 12))
    P, eq = equilibria(p, De)
    print("  eliminant degree", P.degree(), "positive real roots", P.count_roots(0, None))
    for e in eq:
        if e[0] == "inadmissible": print("  inadmissible", e[1]); continue
        S, I, R, inc, out, f = model(p, De); X = S+I+R
        num = {v: sp.N(w, 60) for v, w in zip(X, e)}
        J = sp.Matrix(6, 6, lambda i, j: sp.diff(f[i], X[j]).subs(num))
        ev = sorted((complex(z) for z in J.charpoly().nroots(n=20, maxsteps=500)), key=lambda z: -z.real)
        print("  equilibrium", [sp.N(v, 8) for v in e], "eigenvalues (40-digit numerics) max Re", round(ev[0].real, 5))

print("(2) paper, p. 25-26; its system (15) with Delta_1=Delta_2=1/10 equals Delta=0 with tau*(9/10)")
base = exact(dict(A=[880,10], d=[Q(88,100),Q(1,2)], b=[2,2], a=[Q(9,10),Q(95,100)], g=[Q(3,4),Q(9,10)], x=[Q(95,100)]*2))
c4 = exact(dict(A=[Q(88,100),Q(1,100)], d=[Q(1,10)]*2, b=[2,2], a=[Q(9,10),Q(95,100)], g=[Q(3,4),Q(9,10)], x=[Q(9,10),Q(95,100)]))
for name, p, t, claimed in [("set 1", base, 1, [-774.8283, -393.6846]), ("set 3, tau=0.1 as printed", base, Q(1,10), [1096.7389, -748.7120]),
                            ("set 3, tau=1 (matches its R01)", base, 1, [1096.7389, -748.7120]), ("set 4", c4, Q(1,10), [0.9999, 15.9632])]:
    q = dict(p); q["t"] = [Q(9,10)*t]*2
    P, eq = equilibria(q)
    c1 = 1+Q(p["a"][0])/p["d"][0]+p["g"][0]/(p["d"][0]+p["x"][0]); N0 = Q(p["A"][0])/p["d"][0]
    print(" ", name, "R0 ~", sp.N(r0(q), 5), "| admissible endemic equilibria:", sum(e[0] != "inadmissible" for e in eq), "| all roots I1:", [sp.N(z, 8) for z in P.nroots()])
    print("     N1^0 =", sp.N(N0, 6), " S1 >= 0 needs I1 <=", sp.N(N0/c1, 6), "; paper's I1:", claimed, "-> S1 =", [round(float(N0-c1*Q(str(v))), 3) for v in claimed])

print("(3) Hopf")
y, lam = sp.symbols("y lam")
A2 = 80*(19*y-520)/(11*y+520)
p = dict(EX["W"]); p["A"] = [sp.Integer(1), A2]; p["t"] = [y/400, sp.Integer(1)]
S, I, R, inc, out, f = model(p); X = S+I+R
# equilibrium by linear algebra for a force b_i tau_i /40
pt = []
for i in range(2):
    fo = p["b"][i]*p["t"][i]/40; r = p["g"][i]+p["d"][i]+p["a"][i]
    s, u, w = sp.symbols("s u w")
    sol = sp.solve([p["A"][i]-fo*s-p["d"][i]*s+p["x"][i]*w, fo*s-r*u, p["g"][i]*u-(p["d"][i]+p["x"][i])*w], [s, u, w], dict=True)[0]
    pt.append([sp.factor(sol[k]) for k in (s, u, w)])
sub = {X[k]: pt[k % 2][k//2] for k in range(6)}
res = [sp.factor(sp.together(g.subs(sub))) for g in f]; assert not any(res); print("  equilibrium identity in y holds")
J = sp.Matrix(6, 6, lambda i, j: sp.together(sp.diff(f[i], X[j]).subs(sub)))
cp = J.charpoly(lam).all_coeffs(); cp = [sp.factor(sp.together(c)) for c in cp]
def H(k): return sp.Matrix(k, k, lambda i, j: cp[2*(i+1)-(j+1)] if 0 <= 2*(i+1)-(j+1) <= 6 else 0)
lo, hi = Q(2046,10), Q(2048,10)
for k in range(1, 6):
    h = sp.factor(sp.together(H(k).det(method="berkowitz"))); nu, de = sp.fraction(h)
    nu, de = sp.Poly(nu, y), sp.Poly(de, y)
    simple = sp.gcd(nu, nu.diff()).count_roots(lo, hi) == 0 if nu.degree() else True
    print(f"  Delta_{k}: signs at ends", sp.sign(h.subs(y, lo)), sp.sign(h.subs(y, hi)), "zeros in between", nu.count_roots(lo, hi), "poles", de.count_roots(lo, hi), "zeros simple", simple)
h = cp[6]; nu, de = map(lambda q: sp.Poly(q, y), sp.fraction(h)); print("  a6 sign", sp.sign(h.subs(y, lo)), "zeros", nu.count_roots(lo, hi))
for v in (lo, hi):
    print("  y =", v, "(right,left) =", inertia([c.subs(y, v) for c in cp]), "tau1 =", v/400, "A2 =", sp.N(A2.subs(y, v), 6), "R0 =", sp.N(r0({**p, "A": [1, A2.subs(y, v)], "t": [v/400, 1]}), 6))

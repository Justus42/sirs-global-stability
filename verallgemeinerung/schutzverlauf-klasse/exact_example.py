"""Exact checks (rational arithmetic, sympy).
1. Example C: zeta ~ Gamma(3,1), infectivity R0*rho*exp(-rho t), rho=300, F*=1/30, R0=11/10. Number of roots with Re>0.
2. The same characteristic function for shape 2 has only negative Hurwitz defects, for all rho, F > 0.
3. Theorem 3 construction for a few shapes (floating point, mpmath)."""
import mpmath as mp
import sympy as sp

z, F, r = sp.symbols('z F rho', positive=True)


def char_poly(k):
    """(1+z)^k (rho+z)/z * [1 + F Phat(z) - rho/(rho+z)], Phat = (1-(1+z)^-k)/z"""
    s = sp.symbols('s')
    f = s*(1+s)**k + F*(r+s)*sp.cancel(((1+s)**k-1)/s)
    return sp.Poly(sp.expand(f), s)


def hurwitz(p):
    c = p.all_coeffs(); n = len(c)-1
    H = sp.Matrix(n, n, lambda i, j: c[2*(j+1)-(i+1)] if 0 <= 2*(j+1)-(i+1) <= n else 0)
    return [sp.expand(H[:m, :m].det()) for m in range(1, n+1)]


p3 = char_poly(3)
print('shape 3, polynomial:', p3.as_expr())
val = {F: sp.Rational(1, 30), r: 300}
h = [x.subs(val) for x in hurwitz(p3)]
print('coefficients', [c.subs(val) for c in p3.all_coeffs()])
print('leading Hurwitz minors', h)
q = sp.Poly(p3.as_expr().subs(val), sp.symbols('s'))
print('roots (float)', [sp.N(x, 8) for x in q.nroots(n=30)], ' R0 =', 1+3*val[F])
seq = [sp.Integer(1), h[0]] + [h[i]/h[i-1] for i in range(1, len(h))]
print('Routh column signs', [sp.sign(x) for x in seq], '-> sign changes = roots with Re>0:',
      sum(1 for a, b in zip(seq, seq[1:]) if a*b < 0))
print('shape 2, Hurwitz minors as polynomials in F, rho (all coefficients > 0 means stable):')
for x in hurwitz(char_poly(2)):
    print('  ', x, ' positive coefficients:', all(c > 0 for c in sp.Poly(x, F, r).coeffs()))
print('Theorem 3 construction, latency density Gamma(n, n/d):')
for k, n in ((2.5, 3000), (3, 200), (4, 60), (6, 20)):
    P = lambda s: (1-(1+s)**(-k))/s
    w = max((mp.mpf(i)/50 for i in range(20, 800)), key=lambda w: -mp.re(P(1j*w))/abs(P(1j*w)))
    d = (mp.pi-2*mp.arg(-P(1j*w)))/w
    F0 = abs(1-mp.e**(-1j*w*d))/abs(P(1j*w)); best = None
    for f in (.8, 1, 1.3):
        for dd in (.95, 1, 1.05):
            g = lambda s: 1+F0*f*P(s)-(1+s*d*dd/n)**(-n)
            try:
                s = mp.findroot(g, mp.mpc(.01, w))
            except ValueError:
                continue
            if s.imag > .05 and (best is None or s.real > best[0].real):
                best = (s, F0*f, d*dd)
    print('  shape', k, ' omega', mp.nstr(w, 4), ' Re Phat', mp.nstr(mp.re(P(1j*w)), 4), ' d', mp.nstr(best[2], 4),
          ' R0', mp.nstr(1+k*best[1], 5), ' root', mp.nstr(best[0], 6))

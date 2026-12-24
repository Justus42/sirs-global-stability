"""Exact (sympy). |H(i w)| <= 1 for every F > 0 follows if Re[(r + i w) G(i w)] >= 0. With all death rates free,
r = al + ka + r1, rho = ga + rho1, e = dl + e1, m = nu + m1 (r1, rho1, e1, m1 >= 0 are the death rates of a, y, z, x),
the numerator of that real part is a polynomial in w^2. Prints its coefficients and whether all terms are positive."""
import sympy as sp

al, ka, ga, dl, nu, r1, rho1, e1, m1 = P = sp.symbols("al ka ga dl nu r1 rho1 e1 m1", nonnegative=True)
w = sp.symbols("w", real=True)
r, rho, e, m = al + ka + r1, ga + rho1, dl + e1, nu + m1
s = sp.I * w


def coefficients(sign=1):
    R = (s + r) * (s + rho)
    N = (s + e) * R - dl * (ka * (s + rho) + al * ga)          # G = N / (R D)
    D = (s + m) * (s + e) - sign * dl * nu
    num = sp.expand(N * sp.expand(sp.conjugate(sp.expand(D * (s + rho)))))
    return sp.Poly(sp.expand(sp.re(num)), w)


for name, sign in [("model", 1), ("control, wrong sign of the vaccination term", -1)]:
    p = coefficients(sign)
    print(name)
    for (k,), c in sorted(p.terms()):
        q = sp.Poly(sp.expand(c), *P)
        neg = [t for t in q.terms() if t[1] < 0]
        print(f"  w^{k}: {len(q.terms())} terms, negative {len(neg)}",
              [str(sp.prod(v**a for v, a in zip(P, t[0])) * t[1]) for t in neg][:12])
        if sign == 1 and k >= 4:
            print("     ", sp.factor(c))

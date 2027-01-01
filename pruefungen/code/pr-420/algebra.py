"""Reviewer check of pull request 420, Satz 2 (exact, sympy).  Own route: full state vector with total 1, last state
eliminated, equilibrium not normalised by J; gain g = (dJ/J)/(dF/F) from the linearised chain with reinfection inside the matrix."""
import sympy as sp

a, b, d, e, F, W, z, s, c = sp.symbols('a b d e F W z sigma c', positive=True)


def gain(rates, sus):
    m = len(sus); B = sp.zeros(m)                         # generator at pressure F, infection sends everybody to state 0
    for i in range(m):
        out = rates[i] if i < m - 1 else 0
        B[i, i] -= out + F * sus[i]; B[0, i] += F * sus[i]
        if i < m - 1: B[i + 1, i] += out
    n = B.nullspace()[0].applyfunc(sp.cancel)
    S = sum(sus[i] * n[i] for i in range(m))
    push = sp.Matrix([(S if i == 0 else 0) - sus[i] * n[i] for i in range(m)]) * F       # dn' = B dn + push * u
    # sum(dn) = 0: drop the last state
    R = sp.Matrix(m - 1, m - 1, lambda i, j: B[i, j] - B[i, m - 1])
    x = (z * sp.eye(m - 1) - R).LUsolve(sp.Matrix(push[:m - 1]))
    dS = sum((sus[i] - sus[m - 1]) * x[i] for i in range(m - 1))
    return sp.fraction(sp.cancel(sp.together(1 + dS / S)))


def sq(P):
    k = sp.Poly(P, z).all_coeffs()[::-1]
    return sum(k[i] * (-W)**(i // 2) for i in range(0, len(k), 2))**2 + W * sum(k[i] * (-W)**(i // 2) for i in range(1, len(k), 2))**2


for name, rates, sus, gens, sub in (
        ('(i)  0,sigma,1', [a, d], [0, s, 1], (a, d, e, F, W), e / (1 + e)),
        ('(ii) 0,0,sigma,1', [a, b, d], [0, 0, s, 1], (a, b, d, e, F, W), (d + e) / (a + b + d + e))):
    N, D = gain(rates, sus)
    num, den = sp.fraction(sp.together(sp.expand(sq(D) - sq(N)).subs(s, sub)))
    P = sp.Poly(sp.expand(num), *gens); ie = gens.index(e); iw = gens.index(W)
    sgn = 1 if den.subs({g: 1 for g in gens}) > 0 else -1
    co = [sgn * t for t in P.coeffs()]
    print(name, 'terms', len(co), 'negative', sum(bool(t < 0) for t in co), '| denominator', sp.factor(den),
          '| terms with w^0 and e^0:', sum(1 for mon in P.monoms() if mon[iw] == 0 and mon[ie] == 0),
          '| degree of g in z:', sp.Poly(D, z).degree())

# hand formula in the text for (i), c = rate of the first stage
N, D = gain([c, d], [0, s, 1])
lc = sp.Poly(D, z).LC(); diff = sp.Poly(sp.expand(sq(D) - sq(N)), W)
k = 1 - s; De = d + s * F; E = F**2 * k * s / De
print('coefficient of w^2 as in the text:', sp.simplify(diff.coeff_monomial(W) / lc**2 - (F**2 * (1 - 2 * k * s) + 2 * c * F * s - E**2)) == 0)
print('constant term / [F(D+kc) - cE]:', sp.factor(sp.simplify(diff.coeff_monomial(1) / lc**2 / (F * (De + k * c) - c * E))))
print('no higher powers:', diff.degree() == 1)

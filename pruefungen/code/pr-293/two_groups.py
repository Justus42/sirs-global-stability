"""Side result: two groups, only group 2 infectious. The interior equilibrium is locally asymptotically stable.

Setting: N = (1, 1), rho = (1, 0), mu = (0, 1), gamma_1 = gamma_2 = g, eps = theta = phi = 0, lambda_12 = lambda_22 = c,
lambda_11 = lambda_21 = 0 (time unit chosen so that rho_1 = 1). J > 0 is the force of infection at equilibrium.
Routh-Hurwitz for the quartic: a1..a4 > 0 and a3 (a1 a2 - a3) - a1^2 a4 > 0. All five are quotients of polynomials
in J, g with positive coefficients only. Needs sympy.  Usage: python3 two_groups.py
"""
from fractions import Fraction as F

from sympy import Matrix, Poly, Rational, cancel, eye, factor, fraction, symbols, together

from recheck import Dual, jacobian, flow

J, g, x = symbols("J g x", positive=True)
S1 = 1 / (1 + J)
S2 = S1 ** 2
I1 = J * S1 / (1 + g)
I2 = (J * S2 + I1) / (1 + g)
c = J / I2
M = Matrix([[-(1 + J), 0, 0, -c * S1], [1, -(1 + J), 0, -c * S2],
            [J, 0, -(1 + g), c * S1], [0, J, 1, c * S2 - (1 + g)]])

# M against the general model of recheck.py at one rational point (head counts, first four coordinates)
at = {J: Rational(7, 2), g: Rational(9)}
v = [F(int(q.p), int(q.q)) for q in (e.subs(at) for e in (S1, S2, I1, I2, c))]
p = dict(N=[F(1)] * 2, rho=[F(1), F(0)], mu=[F(0), F(1)], gamma=[F(9)] * 2, theta=[F(0)] * 2, phi=F(0), eta=[F(1, 2)] * 2,
         lam=[[F(0), v[4]]] * 2)
state = v[:4] + [1 - v[0] - v[2], 1 - v[1] - v[3]]
assert all(d.a == 0 for d in flow(p, [Dual(s) for s in state]))
A = jacobian(p, state)
assert all(Rational(A[i][j].numerator, A[i][j].denominator) == M[i, j].subs(at) for i in range(4) for j in range(4))

q = Poly(together((x * eye(4) - M).det(method="berkowitz")).as_numer_denom()[0], x)
a = [cancel(k / q.LC()) for k in q.all_coeffs()]
for name, e in [(f"a{i}", a[i]) for i in range(1, 5)] + [("a3 (a1 a2 - a3) - a1^2 a4", a[3] * (a[1] * a[2] - a[3]) - a[1] ** 2 * a[4])]:
    for part in fraction(factor(together(e))):
        assert all(k > 0 for k in Poly(part, J, g).coeffs())
    print(name, "> 0 for all J, g > 0")

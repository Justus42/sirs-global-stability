"""Every algebraic identity used in verallgemeinerung/hauptsatz/SATZ.md, checked with sympy (exact)."""
import sympy as sp

S = sp.symbols
x, y, z, X, Y, Z = S('x y z X Y Z', positive=True)
g, d, nu, r, t, w, kap = S('gamma delta nu r t w kappa', positive=True)
p, u, b, pi, q, ell, om = S('p u b pi q ell omega', positive=True)
h = lambda s: s - 1 - sp.log(s)
ok = True


def check(name, expr):
    global ok
    res = sp.simplify(sp.expand_log(sp.together(sp.expand(expr)), force=True))
    good = sp.simplify(res) == 0
    ok &= good
    print(('ok    ' if good else 'WRONG ') + name + ('' if good else f'   {res}'))


# equilibrium: choose x*, y*, z* and gamma, delta, nu, r freely; e and muS follow
e = (g * Y + nu * X) / Z
mS = sp.solve(S('m') * (1 - X) - nu * X + d * Z - r * Y, S('m'))[0]
a = mS + nu
D, J = d * Z, r * Y
Ps = X + Y + t * Z
rho, al = r - t * g, a - t * nu
f = t * e - d - t * rho
xi = (g - nu) * X / (g * Ps)
k, R = kap * g * Ps / D, w * rho * Ps / D
chi, lam1 = w * f * Z / D, w * (al - rho) * X / D
A, B = a * X / D, mS / D

xx, zz = p * X, u * Z
yy = pi * Ps - xx - t * zz
P = pi * Ps
base = mS + d * zz - a * xx                    # x' without the infection term
dz = g * yy + nu * xx - e * zz
dP = base - r * yy + t * dz
check("P' formula", dP - (mS - rho * P - (al - rho) * xx - f * zz))
E = J * sp.log(p) - (1 - 1 / p) * base - w * (1 - 1 / pi) * dP - kap * (1 - 1 / u) * dz
one = (sp.log(p) - u + u / p + R * (pi - 1) ** 2 / pi + (1 - 1 / pi) * (chi * (u - 1) + lam1 * (p - 1))
       + k * (1 - 1 / u) * ((1 - xi) * u - pi + xi * p) + A * h(p) + B * h(1 / p))
check("formula (1)", E / D - one)

c = S('chi', positive=True)
pb = pi * b ** 2
lhs2 = (sp.log(pb) - u + u / pb + (pi - 1) ** 2 / pi + c * (1 - 1 / pi) * (u - pb)
        + (1 - 1 / u) * ((1 - c) * u - pi + c * pb))
rhs2 = h(1 / pi) + 2 * h(1 / b) + c * (1 - b) ** 2 + (pi - c * pb) * (u - pi * b) ** 2 / (u * pi ** 2 * b ** 2)
check("formula (2)", lhs2 - rhs2)
check("(1-1/pi)(p-1) = h(p)-h(b^2)+h(1/pi)", (1 - 1 / pi) * (pb - 1) - (h(pb) - h(b ** 2) + h(1 / pi)))

# case I: k = R = 1/(1-xi') = 1-s, chi = 0, lambda' = -ell
s, AA, BB = S('s A B', positive=True)
xi1 = -s / (1 - s)
lhsI = (sp.log(pb) - u + u / pb + (1 - s) * (pi - 1) ** 2 / pi - ell * (1 - 1 / pi) * (pb - 1)
        + (1 - s) * (1 - 1 / u) * ((1 - xi1) * u - pi + xi1 * pb) + AA * h(pb) + BB * h(1 / pb))
rhsI = ((1 - s - ell) * h(1 / pi) + 2 * (1 - s) * h(1 / b) + ell * h(b ** 2) + (AA - s - ell) * h(pb) + BB * h(1 / pb)
        + s * (u - pb) ** 2 / (u * pb) + (1 - s) * (u - pi * b) ** 2 / (u * pi * b ** 2))
check("case I, sum of squares", lhsI - rhsI)

# free rates e, a from here on
e, a = S('e a', positive=True)
rho, al = r - t * g, a - t * nu
f = t * e - d - t * rho
check("(e+t gamma) rho = er - d gamma - gamma f", (e + t * g) * rho - (e * r - d * g - g * f))
sD = d * (nu - g) * X / (e + t * g)
lD = d * g * (rho - al) * X / ((e + t * g) * rho)
check("case I, D(s+ell)", sD + lD - d * X * (nu * r - a * g) / ((e + t * g) * rho))
check("case I, A >= s+ell  <=>  ae >= d nu", a * (e * r - d * g) - d * (nu * r - a * g) - r * (a * e - d * nu))
gP = (g - nu) * X + (e + t * g) * Z
Hsol = sp.solve(f * Z - (1 - nu / g) * rho * X, e)[0]
check("case IIa, rho gamma P* = (er - d gamma) z*", (rho * gP - (e * r - d * g) * Z).subs(e, Hsol))
wa = d * g / (e * r - d * g)
check("case IIa, ell D = d x*(nu r - a g)/(er - d g)",
      (wa * ((rho - al) * X - f * Z) - d * X * (nu * r - a * g) / (e * r - d * g)).subs(e, Hsol))
C = 2 * h(1 / pi) + h(pi * b ** 2) + 2 * h(1 / b) + (1 - b) ** 2 - h(b ** 2)
check("C", C.subs(pi, q / b) - (b * (q ** 2 - 2 * q + 2) / q + 2 / b + sp.log(b) + sp.log(q) - 3))
check("C lower bound, difference", (b * (q ** 2 - 2 * q + 2) / q + 2 / b + sp.log(b) - 3 - (b / q + 1 / b - 2))
      - (b * (q - 1) ** 2 / q + h(1 / b)))

# threshold side
xt, zt, sv, m1, F = S('xt zt s m1 F')
lam = a - sv * nu
esol = (lam * sv + d) / sv
dxt = -a * xt + d * zt - F
dy = F - r * y
dzt = g * y + nu * xt - e * zt
Q = xt + y + sv * zt
check("Q'", (dxt + dy + sv * dzt + lam * Q + (r - sv * g - lam) * y).subs(e, esol))
mI, mR = S('mI mR', positive=True)
sub = {r: g + mI, e: d + mR, a: m1 + nu}
check("r - s gamma - lambda", (r - sv * g - lam).subs(sub) - ((mI - m1) + (g - nu) * (1 - sv)))
check("s equation at s = 1", (nu + e - a - d).subs(sub) - (mR - m1))
T = (e * r - d * g) / (a * e - d * nu)
xe = m1 * e / (a * e - d * nu) - T * y
ze = (g * y + nu * xe) / e
check("equilibrium line x = x0 - T y", (m1 - a * xe + d * ze - r * y).subs(a, m1 + nu))
check("x0", (m1 * e / (a * e - d * nu)).subs(sub) - m1 * (d + mR) / (m1 * (d + mR) + nu * mR))
# section 5
om = S('omega', real=True)
N0, D0 = e * r - d * g, a * e - d * nu
re = (N0 - om ** 2) * (D0 - om ** 2) + om ** 2 * (r + e) * (a + e)
check("Re K numerator", re - (om ** 4 + om ** 2 * (a * r + e ** 2 + d * g + d * nu) + N0 * D0))
print('ALL OK' if ok else 'SOMETHING IS WRONG')

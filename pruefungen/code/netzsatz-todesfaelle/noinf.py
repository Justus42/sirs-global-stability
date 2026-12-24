"""Exact counterexample to the wording 'irgendwo a_i > 0 oder y_i > 0' when the second stage infects nobody."""
import sympy as sp
t = sp.symbols("t", nonnegative=True)
# one city, W^I = 0, W^A = 6 > 0 (so W^A + W^I > 0), all rates 1 except extra deaths d_y = 1; type (B) with nu = 0
Lam = mu = al = ka = ga = de = 1; dy = 1; da = eta = nu = 0; WA = 6
r, rho, e = al + ka + mu + da, ga + mu + dy, de + mu + eta
print("condition (B):", ka * (al + ka + da), "<=", ka * (ga + dy) + al * ga, "  R0 =", sp.Rational(WA * Lam, mu * r))
y = sp.exp(-rho * t); a = sp.Integer(0)
z = sp.Function("z"); zz = sp.dsolve(sp.Eq(z(t).diff(t), ga * y - e * z(t)), z(t), ics={z(0): 0}).rhs
x_ = sp.Function("x"); xx = sp.dsolve(sp.Eq(x_(t).diff(t), Lam - mu * x_(t) + de * zz), x_(t), ics={x_(0): 1}).rhs
J = xx * WA * a
print("residuals:", [sp.simplify(v) for v in (xx.diff(t) - (Lam - mu * xx + de * zz - J), a.diff(t) - (J - r * a), y.diff(t) - (al * a - rho * y), zz.diff(t) - (ka * a + ga * y - e * zz))])
print("start (x,a,y,z) = (1,0,1,0); limit:", [sp.limit(v, t, sp.oo) for v in (xx, a, y, zz)], " -> infection dies out although R0 > 1")

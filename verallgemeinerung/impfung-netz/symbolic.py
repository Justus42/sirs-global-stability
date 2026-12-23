"""Exact checks (sympy) of the formulas in SATZ.md, sections 3 to 6."""
import sympy as sp

al, ka, g, nu, de, L, s, t, rho, b = sp.symbols("alpha kappa g nu delta lambda s t rho b", positive=True)
r, m, A = al + ka, al + g, nu + de          # births are already inside ka, g, nu
Gam = r * g / m


def ok(name, expr):
    assert sp.simplify(expr) == 0, name
    print("ok  ", name)


# city model in deviations: X' = -A X - de (a + y) - J, a' = J - r a, y' = al a - g y,  Z = -(X + a + y)
X, a, y, J = sp.symbols("X a y J")
Z = -(X + a + y)
dX = -A * X - de * (a + y) - J
da = J - r * a
dy = al * a - g * y
dZ = -(dX + da + dy)
ok("X' = -nu X + delta Z - J", dX - (-nu * X + de * Z - J))
ok("Z' contains no J", dZ - ((nu - ka) * X + (g - ka) * y - (ka + de) * Z))
ok("y' contains no J", dy - (-al * (X + Z) - m * y))

den = L**2 + (m + ka + de) * L + m * (Gam + de)
M = sp.Matrix([[L + ka + de, -(g - ka)], [al, L + m]])
sol = M.LUsolve(sp.Matrix([nu - ka, -al]))
Khat = sp.simplify(sol[0])
ok("transform of K", Khat - ((nu - ka) * (L + m) - m * (Gam - ka)) / den)
ok("m (Gamma - kappa) = alpha (g - kappa)", m * (Gam - ka) - al * (g - ka))
H = Gam * (nu + de) / (Gam + de)
ok("H = nu - delta K^(0)", H - (nu - de * Khat.subs(L, 0)))
ok("discriminant", sp.expand((m + ka + de) ** 2 - 4 * m * (Gam + de) - ((m - ka - de) ** 2 - 4 * al * (g - ka))))
ok("poles against m", den.subs(L, -m) - al * (g - ka))
ok("total mass in (a)", de / H * (ka - nu) * m / den.subs(L, 0) - de * (ka - nu) / (Gam * (nu + de)))

# Lemma 1: affine in b = 1/R, values at both ends
lam = -sp.log(rho)
phi = sp.log(s) + rho / s - rho - lam * (b * s + (1 - b) * rho - 1)
h = lambda q: q - 1 - sp.log(q)
ok("Lemma 1, b = 0", sp.expand_log(phi.subs(b, 0) - (h(rho / s) + rho * h(1 / rho)), force=True))
ok("Lemma 1, b = 1/s", sp.expand_log(phi.subs(b, 1 / s) - (sp.log(s) - (1 - 1 / s) * rho * (1 - sp.log(rho))), force=True))
ok("Lemma 1, b = 1, minimum over rho at rho = s",
   sp.simplify(sp.diff(phi.subs(b, 1), rho) - (1 - s) * (1 / s - 1 / rho)))
R = sp.symbols("R", positive=True)
P = R - 1
rh = (R - t) / P
theta = -(P / R) * sp.log(rh)
full = P * h(1 / s) + (1 - 1 / s) * (t - 1) - theta * (s - t)
ok("Lemma 1 is P * phi", sp.expand_log(sp.simplify(full - P * phi.subs(b, 1 / R).subs(rho, rh)), force=True))
Th = P**2 / R * (rh * sp.log(rh) - rh + 1)
ok("Theta' = theta", sp.diff(Th, t) - theta)

# Lemma 2, the only non-trivial case s < 1 < 1 + q (w = 1 - s)
q = sp.symbols("q", positive=True)
k, w = 1 / s - 1 + 2 * sp.log(s), 1 - s
lhs = 2 * q * h(1 / s) + (w**2 - 2 * w * q) / (2 * s) + q**2 / (2 * (1 + q))
ok("Lemma 2, f(q)", sp.expand_log(lhs - (q * k + w**2 / (2 * s) + q**2 / (2 * (1 + q))), force=True))
# minimum over q >= 0 for -1/2 < k < 0, at 1 + q = 1/sqrt(1 + 2k)
K = sp.symbols("K")
root = sp.sqrt(1 + 2 * K)
part = q * K + q**2 / (2 * (1 + q))
ok("Lemma 2, critical q", sp.diff(part, q).subs(q, 1 / root - 1))
ok("Lemma 2, minimum over q", part.subs(q, 1 / root - 1) - (root - 1 - K))
Y = sp.symbols("y", positive=True)                                 # y = sqrt(s)
bound = 1 - 1 / Y**2 + 2 * (1 / Y - Y)                             # upper bound of |k|
W = (1 - Y**2) ** 2 / (2 * Y**2)
ok("Lemma 2, last step", bound + W - (1 - Y**2) / Y + (1 - Y**2) * (1 - Y) ** 2 / (2 * Y**2))
# case (b): D(-p') for p' = D0/D1, and the slopes of ln rho
p1, p2, om, et, x = sp.symbols("p1 p2 omega eta x", positive=True)
pp = p1 * p2 / (p1 + p2)
ok("(b), real poles: a1 a2 = p'^2", (p1 - pp) * (p2 - pp) - pp**2)
pc = (p1**2 + om**2) / (2 * p1)
ok("(b), complex poles: a^2 + omega^2 = p'^2", (p1 - pc) ** 2 + om**2 - pc**2)
rho_c = sp.log(4 * sp.cos(et) ** 2) - 2 * et * sp.cos(2 * et) / sp.sin(2 * et)
ok("(b), slope of ln rho", sp.simplify((sp.diff(rho_c, et) - 2 * (2 * et - sp.sin(2 * et)) / sp.sin(2 * et) ** 2).rewrite(sp.exp)))
ok("(b), real poles, slope of the bound", sp.diff((2 - x) ** 2 / 2 + sp.log(x), x) - (x - 1) ** 2 / x)
b2, X = sp.symbols("b2 X", positive=True)                          # b2 = 1 - kappa, Gamma = 1
ok("(b), bound of 1/(1 + T^2)", 4 * b2 * (m + b2 - X) - (4 * m * b2 - X**2) - (X - 2 * b2) ** 2)
# control: a wrong formula must be noticed
try:
    ok("control", Khat - ((nu - ka) * (L + m) + m * (Gam - ka)) / den)
    raise SystemExit("control failed")
except AssertionError:
    print("ok   control: wrong sign is noticed")

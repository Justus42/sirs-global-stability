"""Reviewer check of pull request 429: the algebraic identities of SATZ.md, sections 2 to 5 and 7 (exact, sympy).
phi is rebuilt here from the differential equations, not from formula (3)."""
import sympy as sp

s, c, F, a, b, be, t, X, w = sp.symbols('sigma c F a b beta t X w', positive=True)
ok = lambda name, e: print(f"{name:52s}", sp.simplify(e) == 0)
L = sp.Symbol('Lambda', positive=True)                                   # ln X2

# section 2: L + kappa*M - C ln(S/rho), from H' with F eliminated, in equilibrium units (delta = 1)
xs = sp.Symbol('xs', positive=True); ps = F * xs; rho = xs + s * ps; zs = rho * F / c; C = rho * F
x, p, z = a * xs, b * ps, w * zs; f = sp.Symbol('f')                     # f = current force of infection
dx, dp = -f * x + p, -s * f * p + c * z - p
H = dx + dp - rho * dx / x + s * ps * be * (dx / x - dp / (s * p))
XX = (x + s * p) / rho; T = b / a
ok("(2),(3): H' = -f(S-rho) + C(phi + ln X)", H + f * (x + s * p - rho) - C * (w * (1 - be / b) - T * (1 - be * XX / b)))
th, et = xs / rho, s * ps / rho; m, n = xs / zs, ps / zs
ok("n/m = k eta/theta", n / m - et / (th * s)); ok("kappa bound: sigma p*/eta = rho", s * ps / et - rho)
W0 = 1 - m * (a - 1) - n * (b - 1); ok("(4)", W0 - 1 - m / th * ((1 - XX) + (1 / s - 1) * et * (1 - b)))

# section 3
X1, X2, om, v = sp.symbols('X1 X2 omega v', positive=True); E = (1 - X1) / (X2 - 1); W = 1 + (1 - om) * E
bh = b * (b / X2 + L - om) / (b - om); l1 = sp.Symbol('l1')              # l1 = ln X1
G = lambda q, y: W * (q / y - 1) + y / X1 - q + l1
fz = lambda q, y: om * (1 - q / y) + q - y / X2 - L
ok("bhat is the zero of f", fz(bh, b)); v0 = 1 / X2 + L / b - 1; V = bh / b - 1
ok("G(bhat,b) in terms of v, v0", G(bh, b) - ((1 - b) * (1 + E) * V + b * E * v0 + b * (1 / X1 - 1) + l1))
r = sp.Symbol('r', positive=True); rhs = ((1 - b + E) * v0 + b * (1 / X1 - 1) + l1).subs(X1, X2 / r).subs(l1, L - sp.log(r))
M2, Mr = X2 * L / (X2 - 1), r * sp.log(r) / (r - 1)
ok("N", b * rhs / (1 - 1 / r) - (b**2 * r / X2 + M2 - b * (1 + Mr)))
M = lambda q: q * sp.log(q) / (q - 1)
ok("R decreases", (r - 1)**2 * (1 + M(r) - 2 * r * sp.diff(M(r), r)) - (r + 1) * (1 - r + r * sp.log(r)))
ok("B'': (b-om)(bhat-M)", (b - om) * (bh - M2) - (b - M2) * (b / X2 - om))
ok("B'': f(q,q)", fz(be, be) - (1 - 1 / X2) * (be - M2))

# sections 4, 5: free variables theta, a2, b2, omega
h = sp.Symbol('eta', positive=True); Y2 = (1 - h) * a + h * b; t2 = b / a
phi2 = lambda q: om * (1 - q / b) - t2 * (1 - q * Y2 / b) - L
F5 = lambda q: fz(q, b).subs(X2, Y2) - h * (1 - t2) * (q - b / Y2)
ok("(5)", phi2(be) - F5(be)); ok("(6)", bh - b / X2 - b * (L - om * (1 - 1 / X2)) / (b - om))
ok("(1-t)b = t(a-b)", (1 - t2) * b - t2 * (a - b)); ok("b/X - t", b / Y2 - t2 - h * b * (a - b) / (a * Y2))
ok("W - X1", W - X1 - (1 - X1) * (X2 - om) / (X2 - 1))

# section 7 (iv)
d = sp.Symbol('delta', positive=True); p_ = 1 / (d / F + 1 + (d + s * F) / c); S = p_ * (d + s * F) / F
ok("1/S at rest", 1 / S - ((d + F) / (d + s * F) + F / c))
ok("1/J falls", sp.diff((d + F) / (F * (d + s * F)), F) * (F * (d + s * F))**2 + d**2 + 2 * s * d * F + s * F**2)

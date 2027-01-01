"""Reviewer check of pull request 436: the algebraic steps of BEWEIS.md that are new compared with SATZ.md (exact, sympy)."""
import sympy as sp
ok = lambda name, e: print(f"{name:58s}", sp.simplify(e) == 0)
b, x, xi, L, l1, om, be, r, s, b1, X1, b2, y = sp.symbols('b x xi Lambda l1 omega beta r s b1 X1 b2 y', positive=True)
# Lemma 2
E = (1 - x) / (xi - 1)
ok('Lemma 2: bracket', (1 - b + E) * (1 - 1 / xi) * (1 - b) / b - (1 - b) / b * ((1 - b) + (b - x) / xi))
ok('Lemma 2: case x <= b', (1 - b)**2 / b + 2 - 1 / b - b)
ok('Lemma 2: case x > b, collected', (1 - b) / b * (1 - x) + b * (1 / x - 1) - (1 - x) * (1 / b + b / x - 1))
ok('Lemma 2: case x > b, square', (1 - s**2) * (2 / s - 1) + 2 * (1 - 1 / s) - (1 - s)**2)
# Lemma 3
W, W1 = sp.symbols('W W1', positive=True); lr = sp.Symbol('lr')
G = lambda W, q, b, X, l: W * (q / b - 1) + b / X - q + l
ok('Lemma 3: G - G\'', G(W, be, b1, X1, l1) - G(W1, be, r * b1, r * X1, l1 + lr) - (W * (be / b1 - 1) - W1 * (be / (r * b1) - 1) - lr))
ok('Lemma 3: endpoint X = 1', G(1, be, b, 1, 0) - (be / b - 1) * (1 - b))
# Lemma 4
f = lambda q, b: om * (1 - q / b) + q - b / xi - L
bs = b2 * (b2 / xi + L - om) / (b2 - om); b0 = xi * om * bs / b2
ok('Lemma 4: b f(beta, b) factors', b * f(bs, b) + (b - b2) * (b - b0) / xi)
M = xi * L / (xi - 1); v0 = 1 / xi + L / b - 1
ok('Lemma 4: -v0/(X2-1)', -v0 / (xi - 1) - (b - M) / (xi * b))
# Theorem A, case A2
P = y * (b1 / X1 - b2 / xi - L)
ok('A2: P', (P - (b1 / X1 * (y - X1 / xi) - y * L)).subs(b1, y * b2))
ok('A2: last identity', L * (1 - X1) / (xi - 1) - (1 - L - X1 / xi) - (1 - X1) * (L * xi / (xi - 1) - 1) - X1 * (L + 1 / xi - 1))
# Lemma 5 with general delta, rebuilt from the differential equations
c, d, sg, Fs, F, a, B = sp.symbols('c delta sigma Fs F a B', positive=True); w = sp.Symbol('w'); xs = sp.Symbol('xs', positive=True)
ps = Fs * xs / d; rho = xs + sg * ps; Js = rho * Fs; zs = Js / c; X_, p_, z_ = a * xs, b * ps, w * zs
dx, dp = -F * X_ + d * p_, -sg * F * p_ + c * z_ - d * p_; S = X_ + sg * p_
th, et, t = xs / rho, sg * ps / rho, b / a
Up = dx + dp - rho * dx / X_ + sg * ps * B * (dx / X_ - dp / (sg * p_))
ok('(9), i.e. U\' + J - rho F = J*(phi + ln X)', Up + S * F - rho * F - Js * (w - t + B * (th + et * t - w / b)))
ok('rest state: c z* = sigma F* p* + delta p*', c * zs - sg * Fs * ps - d * ps)
ok('(1)', -(xs * (a - 1) + ps * (b - 1)) / zs + xs / (zs * th) * ((th * a + et * b - 1) + (1 / sg - 1) * et * (b - 1)))

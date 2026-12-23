"""Exact re-derivation (sympy) of every closed form used in impfung-netz-alle-raten/SATZ.md, sections 3 to 7,
and in impfung-netz-langsam/SATZ.md, sections 6 and 7.  Everything starts from the model in the original rates."""
import sympy as sp

al, ka, ga, de, nu, xs, x, a, y, J = sp.symbols("alpha kappa gamma delta nu xs x a y J", positive=True)
bad = 0


def ok(name, expr, expect=True):
    global bad
    good = sp.simplify(sp.expand_log(sp.together(expr), force=True)) == 0
    bad += good != expect
    print(f"{name:78s}", "ok" if good == expect else "FAILED", flush=True)


# --- model in the original rates (births included), amounts divided by X
r, m = al + ka, al + ga
G = r * ga / m
A = nu + de
dx, da, dy = A * (1 - x) - de * (a + y) - J, J - r * a, al * a - ga * y
# equilibrium with given xs
I = A * (1 - xs) / (G + de)                       # a* + y*
as_, ys, Js = I * ga / m, I * al / m, I * G
ok("equilibrium: x' = 0", A * (1 - xs) - de * (as_ + ys) - Js)
ok("equilibrium: a' = 0", Js - r * as_)
ok("equilibrium: y' = 0", al * as_ - ga * ys)
# --- units of the city: time 1/G, amount I
d1, n1, k1, g1, r1 = de / G, nu / G, ka / G, ga / G, r / G
P = 1 / xs - 1
R = 1 + P
H = (n1 + d1) / (1 + d1)
l = xs / I
ok("l = x*/I = 1/(H P)", l - 1 / (H * P))
n = n1 * l
b = 1 + n
s, e, v = x / xs, a / as_, y / ys
u, T = s - 1, e / v - 1
N = (a + y) / I
z = (A / de - x - a - y) / I
zst = (A / de - xs - I) / I
Q = z - zst
D = n * u - d1 * Q
ok("z* = b/delta", zst - b / d1)
ok("(x' + J)/J* = 1 - D", (dx + J) / Js - (1 - D))
ok("N = 1 - l u - Q", N - (1 - l * u - Q))
aS = as_ / I
ok("a* = 1/r", aS - 1 / r1)
ok("N = v (1 + a* T)", N - v * (1 + aS * T))
zdot = -(dx + da + dy) / I / G
ok("z' = N - 1 + D - (1 - kappa) a* v T", zdot - (N - 1 + D - (1 - k1) * aS * v * T))
ok("theta = gamma/r = gamma a*", g1 / r1 - g1 * aS)
ok("gamma - 1 = (gamma - kappa)/r", g1 - 1 - (g1 - k1) / r1)
ok("gamma - 1 + kappa - gamma/r = kappa (1 - 1/r)", g1 - 1 + k1 - g1 / r1 - k1 * (1 - 1 / r1))
ok("control, wrong sign", g1 - 1 + k1 + g1 / r1 - k1 * (1 - 1 / r1), False)
ok("(ln e)'/G = r (j/e - 1)", da / a / G - r1 * (J / Js / e - 1))
ok("(ln v)'/G = gamma T", dy / y / G - g1 * T)

# --- from here on: units Gamma = 1, free symbols
de, nu, P, s, q, N_, c = sp.symbols("delta nu P s q N c", positive=True)
H, R = (nu + de) / (1 + de), 1 + P
l = 1 / (H * P)
n, p = nu * l, P / R
b = 1 + n
u, w = s - 1, 1 - s
# Q < 0:  Q = -z* q, zeta = 1 - q
ze = 1 - q
D = n * u + b * q
N = 1 - l * u + b * q / de
be = c * q / ze
E_part = (w / s - be) * (1 - D)
ok("[L] (3): h(1/s) + (u/s) D = (w/s)(1-D) + ln s", (1 / s - 1 + sp.log(s)) + u / s * D - (w / s * (1 - D) + sp.log(s)))
ok("[L] (4), c = 1", (E_part.subs(c, 1)) - (ze / s - 1 + n * (q + u) ** 2 / (ze * s)))
M1, M2 = ze * (1 + be * N), 1 + u * D - s * be * (1 - D)
ok("[L] (5): E - ln X + 1 - 1/X = (M2 - zeta/M1)/s", E_part + 1 - 1 / (s * (1 + be * N)) - (M2 - ze / M1) / s)
ok("[L] M1 for c = 1", M1.subs(c, 1) - (1 + q * (N - 1)))
ok("[L] M2 for c = 1", M2.subs(c, 1) - (ze + n * (u + q) ** 2 / ze))
cc = b / (l * R)
k = (1 + P / (1 + de)) / R
g0, K = (1 - nu) * k, cc / de + 1 / R
ok("[L] 1 - c = g0", 1 - cc - g0)
ok("[L] K = (1 + nu/delta) k", K - (1 + nu / de) * k)
eta, ep = w - q, q - w
ok("[L] (6), the terms outside the logarithm", E_part.subs(c, cc) - (ze / s - 1 + g0 * q + n * eta * (w / s - cc * q / ze)))
ok("[L] (6), the logarithm", M1.subs(c, cc) - (1 - g0 * q + b * K * q**2 + b * q * eta / R))
ok("[L] (ii) M1", M1.subs(c, cc) - (1 - g0 * q + b * q * (K * q - ep / R)))
ok("[L] (ii) M2", M2.subs(c, cc) - (ze * (1 + g0 * q) + g0 * (1 - n) * q * ep + n * ep**2 * (1 + cc * q / ze)))
g, W, X, Z = sp.symbols("g0 w X Z", positive=True)
XX = g * q * (1 - W)
d = q - W * (1 / q - 1 + q) - (2 * q - W) * g * (1 - W)
ok("[L] (ii a) q d", q * d - ((q - W) * (1 - XX) - q * ((1 - q) * (1 - W) + XX)))
ok("[L] (ii b) bracket", (g0 - 1 / R + n * P / R) - ((1 - nu) * P / (1 + de) - nu + nu * (1 + de) / (nu + de)) / R)

# Q > 0, nu >= 1: g = Q/z = 1 - 1/zeta
zt = sp.symbols("zeta", positive=True)
D = n * u - b * (zt - 1)
gg = 1 - 1 / zt
Xx = zt / s
phi = lambda t: t - sp.log(1 + t)
Psi = (1 / s - 1 + sp.log(s)) + u / s * D + gg * (1 - D - N_) - phi(gg * N_)
ok("(6)", Psi - ((Xx - 1 - sp.log(Xx)) + n * (Xx - 1) ** 2 / Xx - sp.log(1 / zt) - (2 * gg * N_ - sp.log(1 + gg * N_))))
# Q > 0, nu <= 1: q is now delta Q
D = n * u - q
N = 1 - l * u - q / de
th = q / (1 + q)
gg = H * p * th
Y = u / s
ok("g l = (1 - p) theta", gg * l - (1 - p) * th)
ok("(7)", u / s * D + gg * (1 - D - N) - (n * u * Y + th * (-u * (p - Y) - n * H * p * u + q * (p * (1 + nu / de) - Y))))
ok("1/P - n = (1 - nu) delta/((nu + delta) P)", 1 / P - n - (1 - nu) * de / ((nu + de) * P))
ok("slopes of g at Q = 0 agree for nu <= 1", H * p * de - cc / (b / de))
# step 3, u > 0
yy, pp, t, xi = sp.symbols("y p t xi", positive=True)
U, qq = yy / (1 - yy), t / (1 - t)
f1 = -yy - sp.log(1 - yy) + t * (1 - yy) * (qq - U) - t**2 / 2
ok("(i) p = 1, derivative", sp.diff(f1, yy) - (1 / (1 - yy) - 1 / (1 - t)))
ok("(i) p = 1, value at y = theta", f1.subs(yy, t) - (-t - sp.log(1 - t) - t**2 / 2))
ok("(ii) with n = (1-p)/p", (1 - pp) / pp * U * (yy - t * pp) + t * (pp - yy) * (qq - U)
   - ((1 - pp) * U * yy / pp - t * yy + (pp - yy) * t**2 / (1 - t)))
Kk = xi**2 * (1 - pp / 2) - t * xi + (1 - xi) * t**2 / (1 - t) - pp * t**2 / 2
ok("(ii) p K", pp * Kk - ((pp * xi) ** 2 / 2 + (1 - pp) * (pp * xi) ** 2 / pp - t * pp * xi + pp * (1 - xi) * t**2 / (1 - t) - pp**2 * t**2 / 2))
ok("(ii) K = 0 at p = 1, xi = theta", Kk.subs({pp: 1, xi: t}))
# [I] part D, real part of H on the imaginary axis
om, AA, rr, gm, aa = sp.symbols("omega A r g alpha", positive=True)
Hh = (sp.I * om + rr + de * (1 + aa / (sp.I * om + gm))) * (AA - sp.I * om)
ok("[I] D: Re H |A + i omega|^2", sp.re(sp.expand_complex(Hh)) - (AA * (rr + de) + om**2 + de * aa * (AA * gm - om**2) / (gm**2 + om**2)))
print("failed:", bad)

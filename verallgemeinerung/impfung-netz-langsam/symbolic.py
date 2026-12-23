"""Exact identities used in SATZ.md (sympy).  Units: Gamma = 1, a* + y* = 1, J* = 1."""
import sympy as sp

al, ka, de, nu, P = sp.symbols("alpha kappa delta nu P", positive=True)
u, q, e, Q, x, a, y, z, J, psi, th, g_, r_, T, jr = sp.symbols("u q e Q x a y z J psi theta g r T jr")


def ok(name, expr, expect=True):
    good = sp.simplify(expr) == 0
    print(f"{name:72s}", "ok" if good == expect else "FAILED")


r = al + ka
ga = al / (r - 1)                                   # Gamma = r gamma/(alpha+gamma) = 1
m, A = al + ga, nu + de
H = A / (1 + de)
l, R = 1 / (H * P), 1 + P
n = nu * l
b, i = 1 + n, 1 / R
zs = b / de
as_, ys = ga / m, al / m

ok("Gamma = 1", r * ga / m - 1)
ok("a* + y* = 1", as_ + ys - 1)
ok("r a* = 1", r * as_ - 1)
ok("kappa a* + gamma y* = 1", ka * as_ + ga * ys - 1)
ok("(1 - kappa) a* = (gamma - 1) y*", (1 - ka) * as_ - (ga - 1) * ys)
ok("gamma - 1 = (gamma - kappa)/(alpha + kappa)", ga - 1 - (ga - ka) / r)
X = R * l
ok("A/delta X = x* + 1 + z*", A / de * X - l - 1 - zs)
zz = A / de * X - x - a - y
ok("x' = -nu x + delta z - J", A * (X - x) - de * (a + y) - J - (-nu * x + de * zz - J))
D = nu * (x - l) - de * (zz - zs)
ok("x' + J = 1 - D", A * (X - x) - de * (a + y) - (1 - D))
zdot = -(A * (X - x) - de * (a + y) - J) - (J - r * a) - (al * a - ga * y)
ok("z' = kappa a + gamma y - 1 + D", zdot - (ka * a + ga * y - 1 + D))
Qx = zz - zs
ok("z' = -(1-nu)(x-x*) - (1+delta)Q + (gamma-1)y*(v-e)",
   zdot - (-(1 - nu) * (x - l) - (1 + de) * Qx + (ga - 1) * ys * (y / ys - a / as_)))

# lemma 2 (theta < 1): derivative of the logarithmic term
E, v, je = sp.symbols("E v je", positive=True)
L = (sp.log((1 - th) * v + th * E) - (1 - th) * sp.log(v) - th * sp.log(E)) / ((1 - th) * r_)
Ld = sp.diff(L, E) * E * r_ * (je - 1) + sp.diff(L, v) * g_ * (E - v)
w = th * (E / v - 1) / (1 + th * (E / v - 1))
ok("L' = w (j/e - 1) - (g/r) w T, theta < 1", Ld - (w * (je - 1) - g_ / r_ * w * (E / v - 1)))
L1 = (v / E - 1 - sp.log(v / E)) / r_
Ld1 = sp.diff(L1, E) * E * r_ * (je - 1) + sp.diff(L1, v) * g_ * (E - v)
ok("the same for theta = 1", Ld1 - (w.subs(th, 1) * (je - 1) - g_ / r_ * w.subs(th, 1) * (E / v - 1)))

# Q < 0, nu <= 1
c = b / (l * R)
k = (1 + P / (1 + de)) / R
g0 = (1 - nu) * k
K = c / de + 1 / R
Z = 1 - q
beta = c * q / Z
s = 1 + u
N = 1 - l * u + zs * q
DD = n * u + b * q
ok("1 - c = (1 - nu) k", 1 - c - g0)
ok("K = (1 + nu/delta) k", K - (1 + nu / de) * k)
G = 1 - g0 * q + b * q * (K * q - i * e)
B = Z * (1 + g0 * q) + g0 * (1 - n) * q * e + n * e**2 * (1 + c * q / Z)
ok("zeta (1 + beta N) = G  with u = e - q", (Z * (1 + beta * N) - G).subs(u, e - q))
ok("1 + u D - s beta (1 - D) = B  with u = e - q", (1 + u * DD - s * beta * (1 - DD) - B).subs(u, e - q))
ok("1/s - 1 + (u/s) D = -(u/s)(1 - D)", 1 / s - 1 + u / s * DD + u / s * (1 - DD))
eta = sp.Symbol("eta")                              # -u = q + eta, s = zeta - eta
ok("(5): w (1-D)/s = zeta/s - 1 + q + n eta w/s", ((-u / s) * (1 - DD) - (Z / s - 1 + q + n * eta * (-u) / s)).subs(u, -q - eta))
ok("(5): beta (1-D) = c q + n eta c q/zeta", (beta * (1 - DD) - c * q - n * eta * c * q / Z).subs(u, -q - eta))
B1, G1 = 1 + u * DD - s * q / Z * (1 - DD), Z + q * N
ok("c = 1: B = zeta + n e^2/zeta", (B1 - Z - n * e**2 / Z).subs(u, e - q))
ok("c = 1: G = 1 + q (N - 1)", G1 - 1 - q * (N - 1))
# c = 1, u <= 0
ok("c = 1: identity (4)", 1 / s - 1 + u / s * DD - q / Z * (1 - DD) - (Z / s - 1 + n * (q + u) ** 2 / (Z * s)))

# 0 < Q < 1, nu <= 1
rho = de**2 * P / ((1 + de) * R)
D4 = n * u - de * Q
drift = (1 - nu) * l * u + (1 + de) * Q
K1 = 1 - s * (1 - nu) * de / (R * A)
ok("rho x* = delta^2/(A R)", rho * l - de**2 / (A * R))
ok("identity (7)", u / s * D4 + rho * Q * drift - (n * u**2 / s - de * u * Q * K1 / s + rho * (1 + de) * Q**2))
ok("K1 at s = 1 equals b P/R", K1.subs(u, 0) - b * P / R)
# 0 < Q < 1, nu >= 1
t = 1 / (n * R)
rho2 = t * de**2
ok("t (1 + delta) = (1 + delta/nu) P/R", t * (1 + de) - (1 + de / nu) * P / R)
ok("t x* = 1/(nu R)", t * l - 1 / (nu * R))
ok("rho2 x* nu = delta^2/R", rho2 * l * nu - de**2 / R)

print("controls")
ok("wrong sign in B is noticed", (1 + u * DD - s * beta * (1 + DD) - B).subs(u, e - q), expect=False)
ok("K1 without births of nu is noticed", K1.subs(u, 0) - P / R, expect=False)

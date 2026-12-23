"""Exact identities used in SATZ.md (sympy).  Units: Gamma = 1, a* + y* = 1, J* = 1."""
import sympy as sp

r, ga, de, nu, P = sp.symbols("r gamma delta nu P", positive=True)
s, Q, T, v, p, th, y, n, zeta, X, eps = sp.symbols("s Q T v p theta y n zeta X epsilon", positive=True)
bad = 0


def ok(name, expr, expect=True):
    global bad
    good = sp.simplify(expr) == 0
    bad += good != expect
    print(f"{name:70s}", "ok" if good == expect else "FAILED")


m = r * ga                                          # Gamma = 1
al = m - ga
ka = r - al
As, ys = 1 / r, al / m
H = (nu + de) / (1 + de)
l, R = 1 / (H * P), 1 + P
nn, zs = nu * l, (1 + nu * l) / de
ok("a* + y* = 1", As + ys - 1)
ok("kappa a* + gamma y* = 1", ka * As + ga * ys - 1)
ok("r (gamma - 1) = gamma - kappa", r * (ga - 1) - (ga - ka))
u = s - 1
N = 1 - l * u - Q
D = nn * u - de * Q
e = v * (1 + T)
f = ka * As * e + ga * ys * v
ok("z' = N - 1 + D - (1-kappa) a* v T  for N = a + y",
   (f - 1 + D) - ((As * e + ys * v) - 1 + D - (1 - ka) * As * v * T))
ok("N = v (1 + a* T)", As * e + ys * v - v * (1 + As * T))
ok("gamma - 1 + kappa - gamma/r = kappa (1 - 1/r)", ga - 1 + ka - ga / r - ka * (1 - 1 / r))
ok("the same with a wrong sign (control)", ga - 1 + ka + ga / r - ka * (1 - 1 / r), False)

# nu >= 1, g = 1 - 1/zeta
z1, g = sp.symbols("z1 g", positive=True)
b = 1 + n
DD = n * u - b * (zeta - 1)
lhs = sp.log(s) + (1 / s - 1 + 1 - 1 / zeta) * (1 - DD)
XX = zeta / s
ok("nu >= 1: closed form", sp.expand_log(lhs - (XX - 1 - sp.log(zeta) + sp.log(s) + n * (XX - 1) ** 2 / XX + sp.log(zeta)), force=True))

# nu <= 1, g = H p theta, theta = q/(1+q), q = delta Q
q = de * Q
pp = P / R
t = q / (1 + q)
g1 = H * pp * t
yy = u / s
ok("g l = (1-p) theta", g1 * l - (1 - pp) * t)
ok("nu <= 1: closed form", (u / s) * D + g1 * (1 - D - N)
   - (nn * u * yy + t * (-u * (pp - yy) - nn * H * pp * u + q * (pp * (1 + nu / de) - yy))))
ok("p (1 + 1/P) = 1", pp * (1 + 1 / P) - 1)
ok("1/P - n = (1-nu) delta/((nu+delta) P)", 1 / P - nn - (1 - nu) * de / ((nu + de) * P))
# end points
U = y / (1 - y)
qq = th / (1 - th)
ok("p = 1: derivative in y", sp.diff(-y - sp.log(1 - y) + th * (1 - y) * (qq - U) - th**2 / 2, y) - (1 / (1 - y) - 1 / (1 - th)))
ok("p = 1: value at y = theta", (-y - sp.log(1 - y) + th * (1 - y) * (qq - U) - th**2 / 2).subs(y, th) - (-th - sp.log(1 - th) - th**2 / 2))
ok("n = (1-p)/p: closed form", (1 - p) / p * U * (y - th * p) + th * (p - y) * (qq - U)
   - ((1 - p) / p * U * y - th * y + (p - y) * th**2 / (1 - th)))
x = sp.symbols("x", positive=True)
br = x**2 * (1 - p / 2) - th * x + (1 - x) * th**2 / (1 - th) - p * th**2 / 2
ok("last bracket", p * br - ((p * x) ** 2 / 2 + (1 - p) / p * (p * x) ** 2 - th * p * x + (p - p * x) * th**2 / (1 - th) - p**2 * th**2 / 2))
ok("last bracket, p = 1, x = theta", br.subs({p: 1, x: th}))
# the reserve
w = T / (1 + T)
ok("reserve: w + ln(1-w) + w t = t - ln(1+t)", sp.expand_log(w + sp.log(1 - w) + w * T - (T - sp.log(1 + T)), force=True))
print("failed:", bad)

"""Exact re-derivation (sympy) of the computations in PR 56, SATZ.md, sections 4, 6 and 7."""
import sympy as sp

P = sp.Symbol
mu, nu, de, p, al, ka, ga, f = sp.symbols("mu nu delta p alpha kappa gamma f", positive=True)
x, a, y = sp.symbols("x a y", positive=True)
A = mu + nu + de
X = (mu * (1 - p) + de) / A
zero = lambda e: sp.simplify(sp.together(sp.expand(e))) == 0

# original SAIRS model, in shares; x = X s etc.  f = force of infection (already contains X_j)
z0 = 1 - x - a - y
dx = mu * (1 - p - x) - nu * x + de * z0 - x * f
da = x * f - (al + ka + mu) * a
dy = al * a - (ga + mu) * y
sub = {x: X * x, a: X * a, y: X * y}
dx, da, dy = [sp.expand(e.subs(sub, simultaneous=True) / X) for e in (dx, da, dy)]
J, N = x * f, a + y
print("(1)  x' = A(1-x) - delta N - J:", zero(dx - (A * (1 - x) - de * N - J)))
z = 1 - x - N
print("(2)  x':", zero(dx - ((mu + nu) * (1 - x) + de * z - J)),
      " z':", zero(-dx - da - dy - ((ka - nu) * a + (ga - nu) * y - A * z)),
      " R:", zero(al + ka + mu - ((ka - nu) + (mu + nu) + al)))
print("R0 for one city equals formula (5) of arXiv 2109.05122:",
      zero(X.subs(p, 0) * (P("bA") + al * P("bI") / (ga + mu)) / (al + ka + mu)
           - (P("bA") + al * P("bI") / (ga + mu)) * (de + mu) / ((al + ka + mu) * (nu + de + mu))))
print("condition delta kappa' < gamma'(alpha + kappa') becomes delta(ka-nu) < (ga-nu)(al+ka-nu): by substitution kappa'=ka-nu, gamma'=ga-nu")

# step 3, nu > rho.  x = xs s, z = zs u, N from the sum, xs from the equilibrium (nu-rho) xs = d zs
rho, s, u, zs, c = sp.symbols("rho s u z_s c", positive=True)
g, d = rho + mu, de + rho + mu
e = P("e", positive=True)                                    # e = nu - rho > 0, so A = d + e
xs = d * zs / e
S = (d + e) / d                                              # x + N + z
Ns, N = S - xs - zs, S - xs * s - zs * u
Jy = P("J")
xp = (d + e) * (1 - xs * s) - de * N - Jy
zp = -(xp + Jy - g * N)
part = c * (1 - 1 / s) * (xp + Jy) + c * (1 - 1 / u) * zp    # without -B ln s
B = c * g * Ns
h1 = 1 / s - 1                                               # h(1/s) - ln s
claim = -B * h1 - c * g * xs * (s - 1)**2 / s - c * zs * (d * (u - s)**2 / (u * s) + g * (1 - 1 / s) * (u - 1))
print("(5) exactly:", zero(part - claim))
Q = s * u**2 + (1 - 3 * s) * u + s**2
print("P and discriminant:", zero((u - s)**2 + u * (s - 1) * (u - 1) - Q), zero((1 - 3 * s)**2 - 4 * s**3 + (s - 1)**2 * (4 * s - 1)))

# step 2, nu < rho
m, D = sp.symbols("m D", positive=True)
xq, L = sp.symbols("x_s L")                                  # L = ln s, l = ln u
l = P("l")
X_ = xq * s
lhs = c * m * (1 - 1 / s) * (1 - X_) + D * u * (1 - 1 / s) - (c * m * (1 - xq) + D) * L + D * (1 - 1 / u) * (1 - X_ - (1 - xq) * u)
H = (1 - X_) * ((u / s - 1 - l + L) + (1 / u - 1 + l)) + X_ * (1 / s - 1 + L)
print("(4) exactly:", zero(lhs + c * m * ((1 / s - 1 + L) + xq * (s - 1 - L)) + D * H))

# step 6
w = P("omega", real=True)
r = P("r", positive=True)
lam = sp.I * w
num = (lam + r + de * (1 + al * (g - lam) / (g**2 + w**2))) * (P("A", positive=True) - lam)
AA = P("A", positive=True)
print("Re H |A+iw|^2:", zero(sp.re(sp.expand(num)) - (AA * (r + de) + w**2 + de * al * (AA * g - w**2) / (g**2 + w**2))))

# section 7: shifted model with vr = 1 - (nu - ka)/al
vr = 1 - (nu - ka) / al
yh = vr * y
zt = 1 - x - a - yh
dh = de / vr
mm, ee = A - dh, dh - de
gh = ga + mu - mm
ah = vr * al
print("section 7 model x', a', y^', z':", zero(dx - (mm * (1 - x) + dh * zt + ee * a - J)), zero(da - (J - (ah + mm + ee) * a)),
      zero(vr * dy - (ah * a - (gh + mm) * yh)), zero(-dx - da - vr * dy - (gh * yh - (dh + mm) * zt)))
print("gh - e = ga - nu:", zero(gh - ee - (ga - nu)), "  m >= 0 iff (S):", zero(mm * vr * al - (al * (mu + nu) - (nu - ka) * A)))

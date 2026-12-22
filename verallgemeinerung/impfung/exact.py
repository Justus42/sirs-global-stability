"""Exact algebra behind SATZ.md (sympy)."""
import sympy as sp

s, u, x, xs, n = sp.symbols("s u x xs n", positive=True)
h = lambda r: r - 1 - sp.log(r)
zero = lambda e: sp.simplify(sp.expand(sp.expand_log(e, force=True))) == 0

# step 3, case nu < rho: identity (2), with xs = x/s
H = (1 - x) * (h(n / s) + h(1 / n)) + x * h(1 / s)
print("identity (2):", zero(sp.log(s) - n + n / s + (1 - 1 / n) * (n - 1 + x - x / s * n) - H))
# step 3, case nu >= rho: the quadratic in u and its discriminant
P = s * u**2 + (1 - 3 * s) * u + s**2
print("us * [ (u-s)^2/(us) + (1-1/s)(u-1) ] = s u^2 + (1-3s) u + s^2:", zero((u - s)**2 + u * (s - 1) * (u - 1) - P))
print("discriminant = -(s-1)^2 (4s-1):", zero(sp.discriminant(P, u) + (s - 1)**2 * (4 * s - 1)))

# reduction: x = X0 xi, I = X0 Ih, zh = 1 - xi - N.  Two stages with rates rho1, rho2, general inflow b
mu, nu, de, pb, r1, r2, t, b, f, xi, I1, I2 = sp.symbols("mu nu de pb r1 r2 t b f xi I1 I2", positive=True)
A = mu + nu + de
X0 = (mu * (1 - pb) + de) / A
X, Y1, Y2 = X0 * xi, X0 * I1, X0 * I2
Z = 1 - X - Y1 - Y2
dX = mu * (1 - pb - X) - nu * X + de * Z - X * f
d1 = b * X * f - (r1 + mu + t) * Y1
d2 = (1 - b) * X * f + t * Y1 - (r2 + mu) * Y2
m, zh = mu + nu, 1 - xi - I1 - I2                                   # model without vaccination: births m, rates rho - nu
ok = [zero(dX / X0 - (m * (1 - xi) + de * zh - xi * f)),
      zero(d1 / X0 - (b * xi * f - ((r1 - nu) + m + t) * I1)),
      zero(d2 / X0 - ((1 - b) * xi * f + t * I1 - ((r2 - nu) + m) * I2)),
      zero(-(dX + d1 + d2) / X0 - ((r1 - nu) * I1 + (r2 - nu) * I2 - (de + m) * zh))]
print("reduction to the model without vaccination, x', I1', I2', z':", ok)
# case nu >= rho with one rate: z = A/d - xi - N
rho = sp.symbols("rho", positive=True)
g, d = rho + mu, de + rho + mu
N, J = sp.symbols("N J", positive=True)
z = A / d - xi - N
dx = A * (1 - xi) - de * N - J
print("case nu >= rho:", zero(dx - (d * z + g * N - (nu - rho) * xi - J)), zero(-dx - (J - g * N) - ((nu - rho) * xi - d * z)))
# local stability: numerator of Re H on the imaginary axis
w, al, r = sp.symbols("omega alpha r", positive=True)
He = (sp.I * w + r + de * (1 + al / (sp.I * w + g))) / (sp.I * w + A)
num = A * (r + de) + w**2 + de * al * (A * g - w**2) / (g**2 + w**2)
print("Re H(i omega) |A + i omega|^2:", sp.simplify(sp.re(sp.expand_complex(He)) * (A**2 + w**2) - num) == 0)

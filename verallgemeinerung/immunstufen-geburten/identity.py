"""Exact symbolic checks of SATZ.md, sections 3 and 4. Every printed difference must be 0, the control must not be."""
import sympy as sp

s, v, u, u1, X, Y, z, g, mu, rho = sp.symbols("s v u u1 X Y zeta gamma mu rho", positive=True)
N = 1 - X
M = N - Y
Z1, Z2 = z * M, (1 - z) * M
r = g + mu
d1 = g * Y / Z1 - mu                    # equilibrium of z_1
d2 = d1 * Z1 / Z2 - mu                  # equilibrium of z_2
phi = rho * v
x, y, z1, z2 = X * s, Y * v, Z1 * u1, Z2 * u
new = r * Y * phi * s                   # x f, since X f* = r Y

dx = mu * (1 - x) + d2 * z2 - new
dy = new - r * y
dz1 = g * y - (d1 + mu) * z1
dz2 = d1 * z1 - (d2 + mu) * z2
print("equilibrium is one:", [sp.simplify(e.subs({s: 1, v: 1, u: 1, u1: 1, rho: 1})) for e in (dx, dy, dz1, dz2)])

a = r * M / (g * N)
b1 = r * d2 * Z1 * Z2 / (g**2 * M)
b2 = r * d2 * Z2 / (g * d1)
total = sp.expand(1)


def dU(a, b1, b2):
    return (a * (1 - 1 / s) * dx + (1 - 1 / v) * dy + b1 * (1 - 1 / u1) * dz1 + b2 * (1 - 1 / u) * dz2) / (r * Y)


lam, th = M / N, Y / N
constraint = {u: (1 - X * s - Y * v - Z1 * u1) / Z2}        # the fractions sum to one
c0 = s + th * v * (1 - s)                                  # c without births
F0_rest = -lam * (1 - 1 / s) * u + Z1 * (1 - 1 / u) * (u - u1) + Y * Z1 / M * (1 - 1 / u1) * (u1 - v)
H_rest = -(1 - 1 / s) * (1 - X * s) / N                    # ln s + H_rest = (X h(s) + h(1/s)) / N
k = mu * M / (g * Y)

# step 1:  dU - (phi - v) = 1 - rho c_a - a (...)  with c_a = (1 - k) c0 + k s, and the rest splits in the same ratio
lhs = dU(a, b1, b2) - phi + v
rhs = 1 - rho * ((1 - k) * c0 + k * s) - ((1 - k) * F0_rest + k * H_rest)
print("step 1 and 2, dU/dt:", sp.simplify((lhs - rhs).subs(constraint)))
print("weight a = (1-k) lambda + k:", sp.simplify(a - (1 - k) * lam - k))
print("1 - k = d2 Z2 / (gamma Y):", sp.simplify(1 - k - d2 * Z2 / (g * Y)))
ls = sp.Symbol("log_s")
h_s, h_inv = s - 1 - ls, 1 / s - 1 + ls
print("step 3, N ln s form:", sp.simplify(N * (ls + H_rest) - X * h_s - h_inv))
print("mu = 0 gives the old weights:",
      [sp.simplify(e.subs(mu, 0)) for e in (a - lam, b1 - Y * Z1 / M, b2 - Z1)])
print("control, old weight at x with births (must not be 0):",
      sp.simplify((dU(lam, b1, b2) - phi + v - rhs).subs(constraint).subs(
          {s: 2, v: sp.Rational(1, 2), u1: 1, X: sp.Rational(1, 4), Y: sp.Rational(1, 4), z: sp.Rational(1, 2),
           g: 1, mu: sp.Rational(1, 10), rho: 1})))

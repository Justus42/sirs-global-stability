"""Formula (3), exactly. (a) Per city, as an identity in symbols. (b) A part of two cities with inflow h_1^inf > 0 and
h_2^inf = 0 but h_2(t) > 0 (weak point 1 of the author), in symbols, with the weights only assumed to satisfy the definition of S."""
import sympy as sp
P = lambda s: sp.symbols(s, positive=True)
H = lambda r: r - 1 - sp.log(r)
E = lambda r: r * sp.log(r) - r + 1
def simp(e): return sp.simplify(sp.expand(sp.expand_log(sp.expand(e), force=True)))
xs, ys, s, v, w, F, J = P('xs ys s v w F J'); zs = 1 - xs - ys; X, Y, Z = xs * s, ys * v, zs * w; g = J / ys; d = J / zs
Y1 = 1 - X - Z                                     # y from the constraint; v is then Y1/ys
dx, dy, dz = d * Z - X * F, X * F - g * Y1, g * Y1 - d * Z; v1 = Y1 / ys
lhs = (1 - 1/s) * dx + (1 - 1/v1) * dy + ys * sp.log(w) * dz
rhs = xs * F * (1 - s / v1) + J * (1 + sp.log(s) - v1) - J * ((1 - xs) * E(w) + xs * E(s)) - J * (1 - X) * H(w / s)
print("(a) one city, any force F: difference =", simp(lhs - rhs))
x1, x2, s1, s2, v1, v2, h1i, h1, h2, a11, a12, a21, a22, c1, c2 = P('x1 x2 s1 s2 v1 v2 h1i h1 h2 a11 a12 a21 a22 c1 c2')   # a_ij = M_ij
J1 = a11 + a12 + x1 * h1i; J2 = a21 + a22; F1 = (a11 * v1 + a12 * v2) / x1 + h1; F2 = (a21 * v1 + a22 * v2) / x2 + h2
city = lambda c, x, s, v, F, J: c * (x * F * (1 - s / v) + J * (1 + sp.log(s) - v))
S1 = c1 * J1 - c1 * a11 - c2 * a21; S2 = c2 * J2 - c1 * a12 - c2 * a22; r = h1 / h1i
edge = c1 * (a11 * H(s1) + a12 * H(s1 * v2 / v1)) + c2 * (a21 * H(s2 * v1 / v2) + a22 * H(s2))
Zs = c1 * x1 * h1i * (H(r) - H(r * s1 / v1)) + c2 * x2 * h2 * (1 - s2 / v2)
full = city(c1, x1, s1, v1, F1, J1) + city(c2, x2, s2, v2, F2, J2)
print("(b) two cities, mixed inflow: difference =", simp(full + edge + S1 * H(v1) + S2 * H(v2) - Zs))
print("control, inflow term without H(rho):", simp(full + edge + S1 * H(v1) + S2 * H(v2) - Zs + c1 * x1 * h1i * H(r)) != 0)

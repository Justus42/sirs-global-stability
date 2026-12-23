"""Exact checks (sympy) for the one-city proof, section 4 of literatur/2026-12-23_volltexte-huang-thieme.md.
Written from the model equations, not from the author's program (which is not in the repository)."""
import sympy as sp

mS, mI, mR, nu, ga, de, F, sg, w = sp.symbols("mS mI mR nu gamma delta F sigma omega", positive=True)
s = sp.symbols("s")
a, r, e = mS + nu, ga + mI, de + mR
L, M = r * e - ga * de, a * e - de * nu


def positive(poly, *gens):
    """All coefficients of the expanded polynomial are > 0."""
    return all(c > 0 for c in sp.Poly(sp.expand(poly), *gens).coeffs())


rates = (mS, mI, mR, nu, ga, de)
print("L > 0, M > 0 by positive coefficients:", positive(L, *rates), positive(M, *rates))

# Step 1: transfer function from y to -x, by solving the Laplace-transformed linear system
X, Z = sp.symbols("X Z")
sol = sp.solve([(s + a) * X + (s + r) - de * Z, (s + e) * Z - ga - nu * X], [X, Z], dict=True)[0]
H = ((s + r) * (s + e) - ga * de) / ((s + a) * (s + e) - de * nu)
print("x = -H y:", sp.simplify(sol[X] + H) == 0)
A0 = sp.Matrix([[-a, de], [nu, -e]])
print("poles of H = eigenvalues of the matrix for (x + y, z):",
      sp.expand((s * sp.eye(2) - A0).det() - ((s + a) * (s + e) - de * nu)) == 0)

# Step 2: real part on the imaginary axis
num = lambda t: (t + r) * (t + e) - ga * de
den = lambda t: (t + a) * (t + e) - de * nu
re = sp.expand(sp.expand(num(sp.I * w) * den(-sp.I * w) + num(-sp.I * w) * den(sp.I * w)) / 2)
claim = w**4 + w**2 * (r * a + e**2 + ga * de + de * nu) + L * M
print("numerator of Re H(i omega):", sp.expand(re - claim) == 0)
print("control, one sign wrong:", sp.expand(re - claim + 2 * w**2 * ga * de) == 0)

# Step 3: derivative of V, with W x* = r q(y*)
W, xt, y, ys, g, qs = sp.symbols("W xt y ys g qs", positive=True)
Vdot = (y - ys) / g * (W * (r * qs / W + xt) * g - r * y)
print("V' identity:", sp.simplify(Vdot - ((y - ys) * W * xt - r * (y - ys) * (y / g - qs))) == 0)

# Equilibria: x = x0 - (L/M) y on the equilibrium set of the two equations without infection term
x_, z_, y_ = sp.symbols("x_ z_ y_")
q = sp.solve([mS - a * x_ + de * z_ - r * y_, ga * y_ + nu * x_ - e * z_], [x_, z_], dict=True)[0]
print("x = x0 - (L/M) y in equilibrium:", sp.simplify(q[x_] - (mS * e / M - L / M * y_)) == 0)

# Independent check of local stability: Routh-Hurwitz for the full Jacobian.
# W x* g'(y*) = r (1 - sigma), sigma >= 0 because y/g(y) does not decrease (g' < 0 is allowed: sigma > 1).
J = sp.Matrix([[-(a + F), -r * (1 - sg), de], [F, -r * sg, 0], [nu, ga, -e]])
p = sp.Poly(sp.expand((s * sp.eye(3) - J).det()), s).all_coeffs()
gens = rates + (F, sg)
print("Routh-Hurwitz, coefficients > 0:", [positive(c, *gens) for c in p[1:]])
print("Routh-Hurwitz, d2 d1 - d0 > 0 by positive coefficients:", positive(p[1] * p[2] - p[3], *gens))
at0 = [sp.expand(c.subs(sg, 0)) for c in p[1:]]
print("same with sigma = 0 (g(y) = y):", positive(at0[0], *gens[:-1]), positive(at0[2], *gens[:-1]),
      positive(at0[0] * at0[1] - at0[2], *gens[:-1]))

# The listed conditions on g do not force q(0+) = 1.  g(y) = y/2, all rates 1, no vaccination, W = 3:
v = {mS: 1, mI: 1, mR: 1, nu: 0, ga: 1, de: 1}
x0, rr = (mS * e / M).subs(v), r.subs(v)
print("g = y/2, W = 3: R0 = W x0/r =", 3 * x0 / rr, " but y-equation needs W x = 2 r, x =", 2 * rr / sp.Integer(3), "> x0 =", x0)

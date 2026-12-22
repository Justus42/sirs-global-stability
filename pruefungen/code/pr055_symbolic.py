"""Check of PR 55: exact identities (sympy). Prints True for each one."""
import sympy as sp

g, d, f, l, R, e = sp.symbols("gamma delta f lambda R epsilon", positive=True)
lam = sp.Symbol("lam")

# one city, coordinates (y, z)
x = 1 / (1 + (1 / g + 1 / d) * f)
J = sp.Matrix([[x * (g / x) - g - f, -f], [g, -d]])          # W = gamma/x*
p = sp.expand((lam * sp.eye(2) - J).det())
print("characteristic polynomial, one city:", sp.expand(p - (lam**2 + (f + d) * lam + f * (g + d))) == 0)
print("f = gamma delta (R0-1)/(gamma+delta):", sp.simplify(sp.solve(sp.Eq(1 / x, R), f)[0] - g * d * (R - 1) / (g + d)) == 0)
print("f = delta iff R0 = 2 + delta/gamma:", sp.simplify(sp.solve(sp.Eq(g * d * (R - 1) / (g + d), d), R)[0] - 2 - d / g) == 0)
print("eigenvalues at f = delta: real part -delta:", [sp.simplify(sp.re(r) + d) for r in sp.solve(p.subs(f, d), lam)])
gap = sp.simplify(g / d - (4 * f * (g + d) / (f + d)**2 - 1))
print("wave bound: gamma/delta - omega^2/a^2 =", sp.factor(gap))

# second-order parts of V and V' for two cities, V = sum c_i [G(x) + G(y) + y* G(z)]
n = 2
xs, ys, ga, de, c = (sp.symbols(f"{s}1:{n+1}", positive=True) for s in ("x", "y", "g", "d", "c"))
sg, ze = sp.symbols(f"s1:{n+1}"), sp.symbols(f"t1:{n+1}")
h = sp.Symbol("h")
w12, w21 = sp.symbols("w12 w21", positive=True)
sub = {}
W = [[None, w12], [w21, None]]
zs = [ga[i] * ys[i] / de[i] for i in range(n)]
xe = [1 - ys[i] - zs[i] for i in range(n)]                       # x* from x+y+z = 1
W[0][0] = (ga[0] * ys[0] / xe[0] - w12 * ys[1]) / ys[0]
W[1][1] = (ga[1] * ys[1] / xe[1] - w21 * ys[0]) / ys[1]
c1 = sp.Integer(1)
c2 = xe[0] * w12 * ys[1] / (xe[1] * w21 * ys[0])               # row sums of beta = column sums
C = [c1, c2]
nu = [-(xe[i] * sg[i] + zs[i] * ze[i]) / ys[i] for i in range(n)]
X = [xe[i] * (1 + h * sg[i]) for i in range(n)]
Y = [ys[i] * (1 + h * nu[i]) for i in range(n)]
Z = [zs[i] * (1 + h * ze[i]) for i in range(n)]
dV = 0
for i in range(n):
    F = sum(W[i][j] * Y[j] for j in range(n))
    dx, dy, dz = -X[i] * F + de[i] * Z[i], X[i] * F - ga[i] * Y[i], ga[i] * Y[i] - de[i] * Z[i]
    dV += C[i] * ((1 - xe[i] / X[i]) * dx + (1 - ys[i] / Y[i]) * dy + ys[i] * (1 - zs[i] / Z[i]) * dz)
import random
random.seed(5)
rnd = lambda: sp.Rational(random.randint(1, 60), 60)
good = wrong = 0
for _ in range(20):
    v = {ga[0]: 3 * rnd(), ga[1]: 3 * rnd(), de[0]: 3 * rnd(), de[1]: 3 * rnd()}
    for i in range(n):
        v[ys[i]] = rnd() * v[de[i]] / (v[ga[i]] + v[de[i]]) * sp.Rational(9, 10)
    v[w12], v[w21] = 2 * rnd(), 2 * rnd()
    for q in (*sg, *ze):
        v[q] = rnd() - sp.Rational(1, 2)
    val = lambda q: sp.sympify(q).subs(v)
    second = sp.diff(dV.subs(v), h, 2).subs(h, 0)                # = 2 * (second-order part of V')
    beta = [[val(C[i] * xe[i] * W[i][j] * ys[j]) for j in range(n)] for i in range(n)]
    s, t, u = [v[q] for q in sg], [v[q] for q in ze], [val(q) for q in nu]
    first = sum(beta[i][j] * (s[i] + u[j] - u[i])**2 for i in range(n) for j in range(n))
    D = [val(C[i] * ga[i] * ys[i]) for i in range(n)]
    X0 = [val(q) for q in xe]
    rest = sum(D[i] * ((1 - X0[i]) * ((t[i] - s[i])**2 + t[i]**2) + X0[i] * s[i]**2) for i in range(n))
    good += sp.simplify(second + first + rest) == 0
    wrong += sp.simplify(second + first) == 0
print(f"quadratic form of V' with D_i = c_i gamma_i y_i*: exact in {good} of 20 random rational cases (control without D: {wrong})")

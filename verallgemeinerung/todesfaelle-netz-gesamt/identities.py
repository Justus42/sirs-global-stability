"""Exact checks for SATZ.md: the shift for vaccinated newborn, the values without infection, the weighted sum L."""
import sympy as sp

pos = lambda s: sp.symbols(s, positive=True)
mu, nu, de, al, ka, ga, dA, dY, dZ, p, lam, f = pos("mu nu de al ka ga dA dY dZ p lam f")
x, a, y, z = pos("x a y z")
r, rho, e0 = al + ka + mu + dA, ga + mu + dY, de + mu + dZ
ok = True


def check(name, expr, expect=True):
    global ok
    zero = sp.simplify(sp.together(expr)) == 0
    ok &= zero == expect
    print(f"{name:66s} {'holds' if zero else 'FAILS'}{'' if expect else ' (control, must fail)'}")


def field(x, a, y, z, p, f):
    return (mu * (1 - p) - (mu + nu) * x + de * z - x * f, x * f - r * a, al * a - rho * y,
            mu * p + ka * a + ga * y + nu * x - e0 * z)


# 4: with X = x/sg, A = a/sg, Y = y/sg, Z = (z - zm)/sg the model with p becomes the model with p = 0
zm, sg = mu * p / e0, 1 - p * (mu + dZ) / e0
F, G = field(x, a, y, z, p, f), field(x / sg, a / sg, y / sg, (z - zm) / sg, 0, f)
for name, u, v in zip("xayz", F, G):
    check(f"4 shift, {name}-equation", u / sg - v)
check("4 shift without rescaling x", F[0] - field(x, a, y, z - zm, 0, f)[0], expect=False)
check("4 sg * e0 = de + mu(1-p) + (1-p) dZ", sg * e0 - (de + mu * (1 - p) + (1 - p) * dZ))
x00 = mu * e0 / (mu * e0 + nu * (mu + dZ))
check("4 x0 of the Lean statement = sg * x0 without p", mu * (de + mu + dZ - p * (mu + dZ)) / (mu * (de + mu + dZ) + nu * (mu + dZ)) - sg * x00)
# 5.2: x = X0 - G0 J at an equilibrium, for all rates, G0 > 0
J = pos("J")
aa = J / r
ya = al * aa / rho
sol = sp.solve([mu - (mu + nu) * x + de * z - J, ka * aa + ga * ya + nu * x - e0 * z], [x, z], dict=True)[0]
G0 = sp.together((x00 - sol[x]) / J)
num, den = sp.fraction(sp.factor(G0))
co = sp.Poly(sp.expand(num), mu, nu, de, al, ka, ga, dA, dY, dZ).coeffs() + sp.Poly(sp.expand(den), mu, nu, de, al, ka, ga, dA, dY, dZ).coeffs()
pos_ok = all(c > 0 for c in co) or all(c < 0 for c in co)
ok &= pos_ok
print(f"{'5.2 G0 is a quotient of polynomials with positive coefficients':66s} {'holds' if pos_ok else 'FAILS'}")
# 5.5: determinant
check("5.5 determinant", (mu + nu) * e0 - de * nu - (mu * e0 + nu * (mu + dZ)))
# 5.3, 5.4: one column of the weighted sum, cA = sum u_i c X0_i WA_ij, cI the same with WI
cA, cI = pos("cA cI")
tY = cI / (rho + lam)
tA = (cA + al * tY) / (r + lam)
check("5.3, 5.4 L' = (new infections) - cA a - cI y + lam L", tA * (-r * a) + tY * (al * a - rho * y) - (-cA * a - cI * y + lam * (tA * a + tY * y)))
check("5.3, 5.4 the same with lam forgotten", tA * (-r * a) + tY * (al * a - rho * y) - (-cA * a - cI * y), expect=False)
print("all as expected:", ok)

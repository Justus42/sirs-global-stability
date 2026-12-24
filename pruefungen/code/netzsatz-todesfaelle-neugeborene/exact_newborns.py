"""TODESFAELLE.md, exact, own derivation: section 2 (shift and scaling), R0, Lean formulas, enlarged state set, import."""
import sympy as sp
P = lambda s: sp.symbols(s, positive=True)
al, ka, ga, de, nu, mu, da, dy, et, p, f, h = P("al ka ga de nu mu da dy eta p f h")
X, A, Y, Z = sp.symbols("X A Y Z", real=True)
e = de + mu + et; r = al + ka + mu + da; rho = ga + mu + dy
bad = []


def chk(n, *v, control=False):
    z = all(sp.simplify(q) == 0 for q in v)
    if z == control: bad.append(n)
    print("ok    " if z else "FALSE ", n, "(control)" if control else "")


def field(x, a, y, z, F, p, ea=0, ey=0, birth=mu):
    return [birth * (1 - p - ea - ey) - (mu + nu) * x + de * z - x * F, birth * ea + x * F - r * a, birth * ey + al * a - rho * y,
            birth * p + ka * a + ga * y + nu * x - e * z]


zm = mu * p / e; sg = 1 - p * (mu + et) / e
orig = field(sg * X, sg * A, sg * Y, sg * Z + zm, f, p)
new = field(X, A, Y, Z, f, 0)
chk("shift+scale gives the model without p, same rates", *[o / sg - n for o, n in zip(orig, new)])
chk("control: scale without shift", *[o / sg - n for o, n in zip(field(sg * X, sg * A, sg * Y, sg * Z, f, p), new)], control=True)
chk("sigma e = delta + (1-p)(mu+eta)", sg * e - (de + (1 - p) * (mu + et)))
# old conversion of the rates (valid for size 1 only)
old = [mu * (1 - p) - (mu + nu) * X + de * Z - X * f, None, None]
res = (mu * p + ka * A + ga * Y + nu * X - e * Z) - ((ka + mu * p) * A + (ga + mu * p) * Y + (nu + mu * p) * X - (de + mu * (1 - p) + et) * Z)
chk("old conversion: z-equation defect = mu p (1 - total)", res - mu * p * (1 - X - A - Y - Z))
# Lean formulas
x0 = mu * (de + mu + et - p * (mu + et)) / (mu * (de + mu + et) + nu * (mu + et)); z0 = (nu * x0 + mu * p) / e
chk("Lean: field(diseaseFree) = 0", *field(x0, 0, 0, z0, 0, p))
chk("Lean: x0 = sigma * x0(p=0)  (so nextGen is similar, factor sigma_i/sigma_j)", x0 - sg * x0.subs(p, 0))
m0 = {mu: 0, et: 0, da: 0, dy: 0}
x00, z00 = de / (de + nu), nu * de / (de + nu) / de
chk("Lean, mu = 0 branch: equilibrium of size 1", *[q.subs(m0) for q in field(x00, 0, 0, z00, 0, p)], x00 + z00 - 1)
zeta = mu * p / (e - p * (mu + et))
chk("zeta = z_m/sigma", zeta - zm / sg)
chk("mu - delta zeta = mu (1-p) e/(e - p(mu+eta)) >= 0", mu - de * zeta - mu * (1 - p) * e / (e - p * (mu + et)))
# city of type (A): new total is 1
chk("(A): (1 - z_m)/sigma = 1 for eta = 0", ((1 - zm) / sg - 1).subs(et, 0))
# import of infected people
ea, ey = P("ea ey")
am = mu * ea / r; ym = (mu * ey + al * am) / rho; zz = (mu * p + ka * am + ga * ym) / e
o = field(X, A + am, Y + ym, Z + zz, f, p, ea, ey); B1 = mu * (1 - p - ea - ey) + de * zz
n = [B1 - (mu + nu) * X + de * Z - X * f, X * f - r * A, al * A - rho * Y, ka * A + ga * Y + nu * X - e * Z]
chk("import: shift", *[u - v for u, v in zip(o, n)])
# V' with constant force: algebra per city (weights b)
s, ee, v, ph, D, j = P("s ee v phi D j"); H = lambda q: q - 1 - sp.log(q); c, q = P("c q")
lhs = c * ((1 - 1 / s) * (1 - D) + ph - ee - s * ph / ee + 1) + q * (ee - v - ee / v + 1)
rhs = -c * (H(1 / s) + (1 - 1 / s) * D + H(s * ph / ee)) - q * H(ee / v) + c * H(ph) - c * H(ee) + q * H(ee) - q * H(v)
chk("import: split of V_inf'", sp.expand_log(sp.expand(lhs - rhs), force=True))
print("ALL AS EXPECTED" if not bad else bad)

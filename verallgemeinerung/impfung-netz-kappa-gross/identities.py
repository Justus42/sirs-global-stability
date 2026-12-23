"""Exact checks (sympy) of the identities used in SATZ.md.  Every line must print True, the control lines False."""
import sympy as sp

s, v, Q, al, ga, de, nu, l, eta = sp.symbols("s v Q alpha gamma delta nu ell eta", positive=True)


def zero(e):
    return sp.simplify(sp.together(e)) == 0


# units: Gamma = r ga/m = 1 with r = al + ka, m = al + ga
r = (al + ga) / ga
ka, m = r - al, al + ga
ast, yst = 1 / r, al / m
lam, Del, n, b, u = ka - 1, ka - nu, nu * l, 1 + nu * l, s - 1
N = 1 - l * u - Q
D = n * u - de * Q
y = yst * v
a = N - y
print("a* + y* = 1, ka a* + ga y* = 1:", zero(ast + yst - 1), zero(ka * ast + ga * yst - 1))
print("lambda = (ka - ga) y*:", zero(lam - (ka - ga) * yst))
dQ = N - 1 + D + lam * (N - v)                       # z'
x = l * s
z = Q + b / de
print("z' = ka a + ga y + nu x - de z:", zero(dQ - (ka * a + ga * y + nu * x - de * z)))
dv = m * (N - v)
print("v' from y' = al a - ga y:", zero(dv - (al * a - ga * y) / yst))

zeta = z / (b / de)
c0 = lam / (Del * l)
E0 = nu + de - (1 - nu) * eta * de
beta = b * ((ka + de) / (de * Del * l) + c0 * eta)
G = l * (m - eta * de * Del) * de * Del / (m * b * E0)
Z = v - 1 - eta * de * Q
M = 1 + beta - c0 * Z
B = s - M + beta * zeta
print("zeta' = -(de Del l/b) B:", zero(dQ * de / b + de * Del * l / b * B))
dZ = dv - eta * de * dQ
br = b * (G * B - (zeta - 1)) + (1 - nu) * de / E0 * Z
print("Z' = -(m E0/(de Del)) [ b(G B - zeta + 1) + (1-nu) de/E0 Z ]:", zero(dZ + m * E0 / (de * Del) * br))
print("  control, wrong sign of (1-nu):", zero(dZ + m * E0 / (de * Del) * (b * (G * B - (zeta - 1)) - (1 - nu) * de / E0 * Z)))
print("b zeta/(Del l) - n s/(Del l) - B = (ka a + ga y)/(Del l):", zero((b * zeta - n * s) / (Del * l) - B - (ka * a + ga * y) / (Del * l)))
print("beta(0) - b/(Del l) = b ka/(de Del l):", zero(beta.subs(eta, 0) - b / (Del * l) - b * ka / (de * Del * l)))
print("G beta at eta = 0 is (ka+de)/(nu+de):", zero((G * beta).subs(eta, 0) - (ka + de) / (nu + de)))
e1 = m / (de * Del)
print("Del E0(eta1) = de(ka-nu) - (ga-nu)(r-nu):", zero(Del * E0.subs(eta, e1) - (de * Del - (ga - nu) * (r - nu))))
print("Z' at eta1 is -m(1-nu)/Del Z if E0(eta1) = 0:", zero((dZ + m * E0 / Del * 0 + m * (1 - nu) / Del * Z).subs(eta, e1).subs(de, (ga - nu) * (r - nu) / Del)))
h = lambda q, lnq: q - 1 - lnq
ls, lz = sp.symbols("ls lz")
lhs = h(1 / s, -ls) + u / s * D
rhs = b * (h(zeta / s, lz - ls) - h(zeta, lz)) + n * h(s, ls)
print("h(1/s) + (u/s) D = b[h(zeta/s) - h(zeta)] + n h(s):", zero(lhs - rhs))

th = n / b
Jf = 1 + th * beta
g1 = (nu - 1) * de / (E0 * b * c0)
print("theta - (1 + theta beta) g1 = ell (nu+de) Del/(lambda b E0):", zero(th - Jf * g1 - l * (nu + de) * Del / (lam * b * E0)))

# kernel: zeta -> q, chi -> c, beta free
q, c, be, MM, R = sp.symbols("zeta chi beta M R", positive=True)
L = sp.symbols("ln_s")
d = 1 + be
for name, qq, E in (("beta <= 1", sp.Integer(1), s + 1 - (1 - be) * q), ("beta >= 1", be, s + be)):
    sig = (1 - c**2) / qq
    BB = s - MM + be * q
    F = L + q * (1 / s - 1) + sig * BB + (d / MM - 1) * (BB / qq - (q - 1))
    form = L + q / s - 1 - (d + c**2 * (s + be * q)) / qq + (c**2 * MM + d * E / MM) / qq
    print(name, "form in M:", zero(F - form))
    end = (d + be**2 * q) / s - 1 - be * c**2 * q if qq == 1 else (q + d) / s - 1 - c**2 * q
    print(name, "value at M = s:", zero(F.subs(MM, s) - L - end))
p, t = sp.symbols("p t", positive=True)
et = 1 - p
print("zeta > 1, beta <= 1, critical point:", zero((1 + (1 - p) / t - t - 2 * d + 2 * d * p - (et / t - d * et**2 - et)).subs(t, d * p**2 - p + 1 - be)))
print("  t(1+d eta):", zero(((d * p**2 - p + 1 - be) * (1 + d * et)) - (1 - be * et - 2 * be * d * et**2 + d**2 * et**3)))
print("zeta > 1, beta >= 1, critical point:", zero((1 + (1 - p) / t - 3 - 1 / be - t / be + 2 * d * p / be - et * (1 / t - 1 - d * et / be)).subs(t, p * (d * p - be))))
K = sp.sqrt(1 + s - q)
print("beta = 0 square:", zero(L + q / s - 2 - c**2 * s + 2 * c * K - (L + 1 / s - 1 - (K - c * s) ** 2 / s)))
chi = 1 - sp.log(q) / 2
S1 = sp.Rational(3, 2) * (q * sp.log(q) - q + 1) - q * sp.log(q) ** 2 / 4
print("antiderivative of 1 - chi^2:", zero(sp.expand(sp.diff(S1, q) - (1 - chi**2))), S1.subs(q, 1) == 0)
print("antiderivative of (d/M - 1)/c0 is -(d/c0) h(M/d):", zero(sp.diff(-d * (MM / d - 1 - sp.log(MM / d)), MM) - (d / MM - 1)))
x0 = sp.Rational(54, 100)
ch = 1 - sp.log(x0) / 2
g0 = sp.log(2 + x0) - ch**2 * x0
g1 = 1 / (2 + x0) - ch * (ch - 1)
print("tangent at 0.54, values at 0.54 and 1:", sp.N(g0, 8), sp.N(g0 + g1 * (1 - x0), 8), "slope", sp.N(g1, 8))

# the split F/b = (1-theta) K + theta Phi + (theta - J g1)(d-M)^2/M, and Phi
TH, g_1 = sp.symbols("theta g_1", positive=True)
J = 1 + TH * be
BB = s - MM + be * q
for name, qq, GG, TT in (("beta <= 1", sp.Integer(1), (1 + TH) / J, 2 * s - (1 - be) * q - MM), ("beta >= 1", be, 1 / be, (1 + 1 / be) * s - MM / be)):
    left = J * (GG * BB - (q - 1) - g_1 * (d - MM))
    right = TH * TT + (1 - TH) * (BB / qq - (q - 1)) + (TH - J * g_1) * (d - MM)
    print(name, "split of the bracket of W:", zero(left - right))
    Phi = q / s - q + s - 1 + (1 - 1 / q) * BB / qq + (d / MM - 1) * TT
    if qq == 1:
        pp, rr = s / MM, MM / q
        print("  Phi:", zero(Phi - ((1 - pp) * rr + (1 / pp - 1 + be**2) / rr - 2 * d * (1 - pp))), zero(1 / t - 1 + be**2 - d**2 * (1 - t) - (1 - d * t) ** 2 / t))
    else:
        pp, rr = s * d / MM, MM / (d * q)
        print("  Phi:", zero(Phi - (1 / (pp * rr) + (d - pp) * rr / be + (1 + 1 / be) * pp - 3 - 1 / be)))
yy, k = sp.symbols("y k", positive=True)
print("  (y-1)^2 (2y+1-k)/(y^2+k):", zero(2 * yy + (1 + k) ** 2 / (yy**2 + k) - 3 - k - (yy - 1) ** 2 * (2 * yy + 1 - k) / (yy**2 + k)))

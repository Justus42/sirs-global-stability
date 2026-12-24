"""Exact checks of SATZ.md (deaths, network), starting from the model. Own derivation; nothing imported from the author.
Each identity is reduced to zero by sympy. Lines marked 'control' must fail."""
import sympy as sp
R = sp.Rational
bad = []


def chk(name, e, control=False):
    z = sp.simplify(sp.together(sp.expand(e))) == 0
    if z == control:
        bad.append(name)
    print(("ok    " if z else "FALSE ") + name + (" (control, must be FALSE)" if control else ""), flush=True)


P = lambda s: sp.symbols(s, positive=True)
x, a, y, z, J, Lam, mu, nu, al, ka, ga, de, da, dy, eta = P("x a y z J Lam mu nu al ka ga de da dy eta")
# --- section 3 from the model
for case, sub in (("nu=0", {nu: 0}), ("eta=0", {eta: 0})):
    rh = de / (de + eta); py = rh * ga / (ga + dy); ph = (rh * ka + al * py) / (al + ka + da); psi = 1 - ph
    dx = Lam - (mu + nu) * x + de * z - J
    dA = J - (al + ka + mu + da) * a
    dY = al * a - (ga + mu + dy) * y
    dZ = ka * a + ga * y + nu * x - (de + mu + eta) * z
    S = ph * x + ph * a + py * y + rh * z
    dS = ph * dx + ph * dA + py * dY + rh * dZ
    alh, kah, gah, deh = al * py / ph, rh * ka / ph, ga + dy, de + eta
    chk(f"3 a, {case}", (ph * dA - (ph * J - (alh + kah + mu) * ph * a)).subs(sub))
    chk(f"3 y, {case}", (py * dY - (alh * ph * a - (gah + mu) * py * y)).subs(sub))
    chk(f"3 z, {case}", (rh * dZ - (kah * ph * a + gah * py * y + rh * nu * x - (deh + mu) * rh * z)).subs(sub))
    chk(f"(2), {case}", (dS - (ph * Lam - mu * S - psi * (deh * rh * z - nu * x))).subs(sub))
    chk(f"(B): sign of gah-kah, {case}", ((gah - kah) * (ka + al * ga / (ga + dy)) - ((ka * (ga + dy) + al * ga) - ka * (al + ka + da))).subs(sub))
chk("(2) with nu, eta > 0 both", dS - (ph * Lam - mu * S - psi * (deh * rh * z - nu * x)), control=True)

# --- Lemma 3: left side of (4) in scaled variables, u^2/(phi s) replaced by u^2/s
s, ze, A, l, n, zs, ps, m = P("s ze A l n zs psi mu")
g, N = sp.symbols("g N", real=True)          # scaled N, g = g(ze)
b = 1 + n
so, zo, No = s / A, ze * zs / A, N / A       # unscaled
Ss = 1 + l + zs
So = l * so + No + zo
dl = (b - m * (1 + zs)) / zs
Yo = dl * zo - n * so - 1 + m * (1 + zs)
u = so - 1
h = lambda q: q - 1 - sp.log(q)
lhs = h(1 / so) + (1 - 1 / so) * (m * l * u - Yo) - ((1 - A) / ps * (-m * (So - Ss) - ps * Yo)
      + A * g * (n * so - dl * zo - m * (So - l * so))) - g * N        # last: -A g (ka a + ga y) >= -g N - cost
Yh = b * (ze - 1) - n * (s - 1)
K = (1 + zs) * (1 / s - 1) * (A - ze) + l * (s - A)**2 / (s * A) + Ss * (1 - A)**2 / (ps * A) + (1 / A - 1) * zs * ze * g + g * (N - ze)
Nval = 1 - l * (s - 1) - zs * ((ze - 1) - ps * ze * g)
E = h(A) + h(1 / s) + (1 / s - 1) * Yh + g * (1 + Yh - N) + m * K
d = sp.expand_log(lhs - E, force=True).subs(N, Nval)
chk("(8) Lemma 3", d)
chk("(8) with N free (must need (7))", sp.expand_log(lhs - E, force=True), control=True)
chk("(7) gives N", (l * s + Nval + ze * zs) - (Ss + ps * ze * zs * g))

# --- 8a: mu(1+zs)=b
M = b + m * l * (1 + s); G = g * (b - m) * ze
EE = E.subs(ps, 1).subs(zs, b / m - 1)
rest = sp.simplify(EE - h(A) - A * M / s - (M + G) / A)
chk("8a: rest free of A", sp.diff(rest, A))
q = P("q")
W = sp.symbols("W", positive=True)           # W = sqrt(M(M+G))
r16 = 2 * h(q) + n * (1 / q**2 - 3 + 2 * q) + 2 * m * l * (1 - q)**2 / q + 2 * q * (W - (b + m * l * (1 + 1 / q**2))) - g * (b - m) - g * n * (s - 1) + (1 - m) * g * (1 - N)
chk("(16)", sp.expand_log((rest + 2 * q * W - r16).subs(s, 1 / q**2), force=True))
# --- 8b
E1 = E.subs(m, 1).subs(ps, 1)
chk("8b linear in z*", sp.diff(E1, zs, 2)); chk("8b N cancels", sp.diff(E1, N))
E0 = E1.subs(zs, 0)
T0q = 2 * h(q) + 2 * l * (1 - q)**2 / q + n * (ze - s) * (g - (s - 1) / s)
# minimise A-terms separately: l (s-A)^2/(sA) + (1+l)(1-A)^2/A + A/s ...
r = sp.simplify(E0 - h(A) - n * (ze - s) * (g - (s - 1) / s) - h(1 / s))
print("   8b A-terms:", sp.factor(r))
chk("8b min l-part", (A * (1 + 1 / s) * l + l * (s + 1) / A - 4 * l - (l * (s - A)**2 / (s * A) + l * (1 - A)**2 / A)))

# --- 7 at mu=0
Y7 = b * ze - n * s - 1
F = h(1 / s) - (s - 1) / s * Y7 + g * (1 + Y7 - N)
X1 = ze / s
chk("7a", sp.expand_log((F - (h(X1) + n * (X1 - 1)**2 / X1 + sp.log(ze) - g * N)).subs(g, 1 - 1 / ze), force=True))
yy, th, p, w, rr = P("y theta p w varrho")
uu = yy / (1 - yy); mm = th / (1 - th); ll = (1 - p) / p
xi = mm / b; gg = p * th
F1 = h(1 / s).subs(s, 1 / (1 - yy)) + xi * (gg - yy) + gg * ll * uu + n * (xi - uu) * (gg - yy) - gg**2 / 2
chk("7b (11)->theta form", sp.expand_log(F1 - (h(1 - yy) + n * uu * (yy - th * p) + th * (p - yy) * (mm - uu) - p**2 * th**2 / 2), force=True))
F7b = -(s - 1) / s * (Y7) + g * (Y7 - l * (1 - s))
V = w / (1 - w)
chk("7b u<0", F7b.subs({ze: 1 + rr, s: 1 - w}) - (rr * V + g * rr + n * (rr + w) * (g + V) - g * l * w))
# 7c-e: M1, M2
aa = sp.symbols("a", positive=True)
D = -Y7; be = aa / ze
M2 = 1 + (s - 1) * D - s * be * (1 - D)
Fz = (s - 1) / s * D - be * (1 - D) + 1 / s - 1 + 1        # ln Z >= 1-1/Z part
chk("(12): 1+... = M2/s", (1 / s - 1 + (s - 1) / s * D - be * (1 - D) + 1) - M2 / s)
chk("7c M2", (M2 - (ze + n * (ze - s)**2 / ze)).subs(aa, 1 - ze))
c = b / (1 + l); g0 = 1 - c; ep = sp.symbols("e")
sb = {aa: c * rr, s: 1 - rr + ep, ze: 1 - rr}
chk("(14) M2", (M2.subs({aa: c * (1 - ze)}).subs(s, ze + ep) - (ze * (1 + g0 * (1 - ze)) + g0 * (1 - n) * (1 - ze) * ep + n * ep**2 * (1 + c * (1 - ze) / ze))))
chk("(14) M1", (1 - rr) + c * rr * (1 + l * w) - (1 - g0 * rr + b * l / (1 + l) * rr * w))
sg = P("sigma"); aq = aa
zz = n * (1 - aa) / b
F7e = (1 / s - 1) * (1 - D) - (aa / ze) * (1 - D)
chk("7e", sp.simplify(F7e.subs(ze, zz).subs(s, sg * (1 - aa)) - (n * (sg - 1)**2 / sg + aa * (sg - 1))))
ta = P("tau"); sig = 1 - ta
A2 = 1 + aa + (1 - aa) * ta; A1 = aa * (2 - aa) + (1 - aa)**2 * ta
chk("7e product", A2 * sig * (1 - aa * ta) + ta**2 * A1 - 1 - sig * (aa - aa * (2 + aa) * ta - (1 - aa) * ta**2))
chk("7e A1,A2 from I", (1 - aa + (1 + 1 / n) * (aa + (1 - aa + n * aa) * (aa + (1 - aa) * ta))) - (A2 + n * aa * (aa + (1 - aa) * ta) + A1 / n))
om = P("omega"); zt = 1 - rr; ss = zt + rr * om
chk("7d (ii) end", om * rr**2 * ss + zt**2 * (1 - om * rr / 4) + zt * om * rr * ss - zt * om + zt * om**2 * rr * ss
    - (zt**2 * (1 - om) - zt**2 * om * rr / 4 + om**2 * rr * (rr**2 + rr * zt + zt**2) + om**3 * rr**2 * zt))
# 8a case 5 polynomial
chk("8a poly", 6 * q**3 - (3 * q - 1 - q**2) * (1 + q)**2 - (q**4 + 5 * q**3 - 4 * q**2 - q + 1))
# --- [E] statement L: Re P(i w) > 0 numerators
o, rt, rho, e, D_, k2, g2 = P("o r rho e d kappa gamma")
# r = al+ka+m1, rho = ga+m2, e = de+m3, x-death m0
m0, m1, m2, m3 = P("m0 m1 m2 m3")
La = sp.I * o
r_ = al + ka + m1; ro = ga + m2; e_ = de + m3
NN = (La + e_) * (La + r_) * (La + ro) - de * (ka * (La + ro) + al * ga)
DD = (La + m0 + nu) * (La + e_) - de * nu
o_real = lambda ex: sp.expand(ex)
num = sp.expand(NN * sp.expand((ro - La) * ((m0 + nu - La) * (e_ - La) - de * nu)))
re = sp.expand(sp.re(num) if False else (num + num.subs(sp.I, -sp.I)) / 2)
po = sp.Poly(re, o)
print("   Re P numerator, coefficients of w^2k: number of monomials, all positive:",
      [(mon[0], len(sp.Poly(cf, al, ka, ga, de, nu, m0, m1, m2, m3).terms()), all(t[1] > 0 for t in sp.Poly(cf, al, ka, ga, de, nu, m0, m1, m2, m3).terms())) for mon, cf in po.terms()])
print("ALL AS EXPECTED" if not bad else ("PROBLEMS: " + str(bad)))

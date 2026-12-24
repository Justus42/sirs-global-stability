"""Exact identities behind SATZ.md (sympy)."""
import sympy as sp

ok = True


def check(name, expr, expect=True):
    global ok
    res = sp.simplify(sp.together(sp.expand(sp.together(expr)))) == 0
    ok &= res == expect
    print(f"{name:74s} {'holds' if res else 'FAILS'}{'' if expect else ' (control, must fail)'}", flush=True)


pos = lambda s: sp.symbols(s, positive=True)
# --- 3: reduction
Lam, mu, nu, al, ka, ga, de, da, dy, eta, x, a, y, z, J, nu0 = pos("Lam mu nu al ka ga de da dy eta x a y z J nu0")
for label, eta_, nu_ in (("eta=0", sp.Integer(0), nu), ("nu=0", eta, sp.Integer(0))):
    r0, ry, e = al + ka + mu + da, ga + mu + dy, de + mu + eta_
    ret = de / (de + eta_)
    py = ret * ga / (ga + dy)
    pa = (ret * ka + al * py) / (al + ka + da)
    dx = Lam - (mu + nu_) * x + de * z - J
    A_, Y_, Z_ = pa * a, py * y, ret * z
    dA, dY, dZ = pa * (J - r0 * a), py * (al * a - ry * y), ret * (ka * a + ga * y + nu_ * x - e * z)
    kR, aR, gR, dR = ret * ka / pa, al * py / pa, ga + dy, de + eta_
    check(f"3 a-equation, {label}", dA - (pa * J - (aR + kR + mu) * A_))
    check(f"3 y-equation, {label}", dY - (aR * A_ - (gR + mu) * Y_))
    check(f"3 z-equation, {label}", dZ - (kR * A_ + gR * Y_ + ret * nu_ * x - (dR + mu) * Z_))
    S = pa * x + A_ + Y_ + Z_
    check(f"3 S-equation, {label}", pa * dx + dA + dY + dZ - (pa * Lam - mu * S - (1 - pa) * (dR * Z_ - nu_ * x)))
    check(f"3 S-equation with psi doubled, {label}", pa * dx + dA + dY + dZ - (pa * Lam - mu * S - 2 * (1 - pa) * (dR * Z_ - nu_ * x)), expect=False)
    check(f"3 condition (B), {label}", (kR - gR) * sp.together(pa) * (al + ka + da) * (ga + dy) / ret
          - (ka * (al + ka + da) - ka * (ga + dy) - al * ga) * (ga + dy))

# --- 5: scaling identity.  hatted variables: s, ze, N, f = ka a + ga y scaled by A
s, ze, A, l, n, zs, psi, m, g, f, N = pos("s ze A l n zs psi m g f N")
b = 1 + n
Ss = 1 + l + zs
st, zt, ft = s / A, ze / A, f / A                        # true values
S = (Ss + psi * zs * ze * g) / A                          # stationarity A S = S* + psi z g
Nt = S - l * st - zs * zt
delta_z = b - m * (1 + zs)                                # delta z*
Yt = delta_z * (zt - 1) - n * (st - 1)
dS = -m * (S - Ss) - psi * Yt
dz = ft + n * st - delta_z * zt - m * (S - l * st)
lnA, lns = sp.symbols("lnA lns")
H1 = 1 / st - 1 + lns - lnA                               # h(1/s_true), lns = ln of the scaled s
Etrue = H1 + (1 - 1 / st) * (m * l * (st - 1) - Yt) - (1 - A) / psi * dS - A * g * dz
Nh = A * Nt
Y = b * (ze - 1) - n * (s - 1)
E0 = (A - 1 - lnA) + (1 / s - 1 + lns) + (1 / s - 1) * Y - g * (f - 1 - Y)
K = ((1 + zs) * (1 / s - 1) * (A - ze) + l * (s - A)**2 / (s * A) + Ss * (1 - A)**2 / (psi * A)
     + (1 / A - 1) * zs * ze * g + g * (Nh - ze))
check("5 E = E0 + mu K after scaling", Etrue - E0 - m * K)
check("5 scaled N", Nh - (1 - l * (s - 1) - zs * (ze - 1) + psi * zs * ze * g))
check("5 the same with K without its last term", Etrue - E0 - m * (K - g * Nh), expect=False)

# --- corner delta = 0 and minimising over A (psi = 1); r2 stands for M + G
w, q, M = sp.symbols("w q M", positive=True)
zc = b / m - 1
c1 = (E0 + m * K).subs(psi, 1).subs(zs, zc)
Nc = sp.symbols("Nc")
c1 = (E0 + m * (K - g * Nh)).subs(psi, 1).subs(zs, zc) + m * g * Nc
Mm = b + m * l * (1 + s)
Gm = g * (b - m) * ze
want = ((A - 1 - lnA) + (1 / s - 1 + lns) + A * Mm / s + (Mm + Gm) / A - b * (1 + 1 / s) - 4 * m * l + n * (s - 1)**2 / s
        - g * (b - m) - g * n * (s - 1) - g * (f - Nc) + g * (1 - m) * (1 - Nc))
check("8a corner as A M/s + (M+G)/A + rest", c1 - want)
# mu = 1, z* = 0
e1 = (E0 + K - g * Nh).subs(m, 1).subs(psi, 1).subs(zs, 0) + g * Nc
want = ((A - 1 - lnA) + (1 / s - 1 + lns) + A / s + 1 / A - 1 - 1 / s + l * ((s - A)**2 / (s * A) + (1 - A)**2 / A)
        + n * (ze - s) * (1 / s - 1 + g) - g * (f - Nc))
check("8b mu = 1, z* = 0", e1 - want)

# --- 6
u, xi, rho, be, D, B = sp.symbols("u xi rho be D B")
X = ze / s
Y6 = b * (ze - 1) - n * (s - 1)
check("7 nu >= 1", (1 / s - 1) + (1 / s - 1) * Y6 + (1 - 1 / ze) * (1 + Y6) - (X - 1 + n * (X - 1)**2 / X))
rho_ = 1 - ze
u_ = s - 1
D_ = n * u_ + b * rho_
c = b / (1 + l)
g0, ph = (l - n) / (1 + l), l / (1 + l)
bet = c * rho_ / ze
w_ = 1 - s
M1 = ze * (1 + bet * (1 + l * w_))
M2 = 1 + u_ * D_ - s * bet * (1 - D_)
ep = rho_ - w_
check("7 M1", M1 - (1 - g0 * rho_ + b * ph * rho_ * w_))
check("7 M2", M2 - (ze * (1 + g0 * rho_) + g0 * (1 - n) * rho_ * ep + n * ep**2 * (1 + c * rho_ / ze)))
check("7 M2 with a wrong sign", M2 - (ze * (1 + g0 * rho_) - g0 * (1 - n) * rho_ * ep + n * ep**2 * (1 + c * rho_ / ze)), expect=False)
check("7 (i)", (w_ / s - bet) * (1 - D_) - (ze / s - 1 + g0 * rho_ + n * (w_ - rho_) * (w_ / s - c * rho_ / ze)))
al_, sg = pos("aa sg")
ze2 = n * (1 - al_) / b
s2 = (1 - al_) * sg
be2 = al_ / ze2
D2 = n * (s2 - 1) + b * (1 - ze2)
check("7 second branch", ((1 - s2) / s2 - be2) * (1 - D2) - (n * (sg - 1)**2 / sg + al_ * (sg - 1)))
th, p, yy = pos("th p yy")
lp = (1 - p) / p
mm = th / (1 - th)
uu = yy / (1 - yy)
gg = p * th
E1 = -yy * (mm - n * uu) + gg * (mm - n * uu + lp * uu)
check("7 theta form", E1 - (n * uu * yy + th * (-uu * (p - yy) - n * p * uu + mm * (p - yy))))
# 7e: the product; 8a case 3: b(xi - ze g) for both forms of the slope
a_, t_, xx, ll, nn = pos("a_ t_ xx ll nn")
A1, A2 = a_ * (2 - a_) + (1 - a_)**2 * t_, 1 + a_ + (1 - a_) * t_
check("7e product", A2 * (1 - t_) * (1 - a_ * t_) + t_**2 * A1 - 1 - (1 - t_) * (a_ - a_ * (2 + a_) * t_ - (1 - a_) * t_**2))
mx = (1 + nn) * xx
f1, f2 = mx / (1 + mx), 1 - 1 / (2 * mx)
J1 = mx / f2 - nn / ll - (f2 - sp.Rational(1, 2)) / (f2 * ll)
check("8a case 3, f = m/(1+m)", (1 + nn) * (xx - (1 + xx) * f1 / (1 + ll)) - f1 / (1 + ll) * ll * (1 - nn / ll + mx))
check("8a case 3, f = 1 - 1/(2m)", (1 + nn) * (xx - (1 + xx) * f2 / (1 + ll)) - f2 / (1 + ll) * ll * J1)
# 2b: a closed city; G of the open city (report [E], section 4) with all death rates zero
La, al0, ka0, ga0, de0, nu0 = pos("La al0 ka0 ga0 de0 nu0")
r00 = al0 + ka0
RR = (La + r00) * (La + ga0)
Gopen = ((La + de0) * RR - de0 * (ka0 * (La + ga0) + al0 * ga0)) / (RR * ((La + nu0) * (La + de0) - de0 * nu0))
Pcl = (La + r00 + de0 + de0 * al0 / (La + ga0)) / (La + de0 + nu0)
check("2b transfer function", (La + r00) * Gopen - Pcl)
om = sp.symbols("om", positive=True)
rePart = sp.re(sp.expand_complex(Pcl.subs(La, sp.I * om)))
B0 = de0 + nu0
check("2b real part", rePart * (om**2 + B0**2) - (B0 * (r00 + de0) + om**2 + de0 * al0 * (B0 * ga0 - om**2) / (ga0**2 + om**2)))
check("2b real part with a wrong sign", rePart * (om**2 + B0**2) - (B0 * (r00 + de0) + om**2 + de0 * al0 * (B0 * ga0 + om**2) / (ga0**2 + om**2)), expect=False)
print("all as expected:", ok)

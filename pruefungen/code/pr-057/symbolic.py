"""Own exact re-derivation of every algebraic step in SATZ.md (pull request 57, head f71851d).  No code from the pull request is used."""
import sympy as sp

results = []


def zero(name, expr):
    ok = sp.simplify(sp.expand_log(sp.together(sp.expand(expr)), force=True)) == 0
    results.append(ok)
    print(f"{'ok   ' if ok else 'FAILS'} {name}")


def zero_rational(name, expr):
    ok = sp.cancel(sp.together(expr)) == 0
    results.append(ok)
    print(f"{'ok   ' if ok else 'FAILS'} {name}")


pos = lambda s: sp.symbols(s, positive=True)
h = lambda r: r - 1 - sp.expand_log(sp.log(r), force=True)
p, u, v, F, X, Z = pos("p u v F X Z")                           # relative state, relative force, equilibrium x*, y*, z*
ln = sp.log

# ---------- Model I: three death rates written directly as m1, m2, m3 (S, I, R) ----------
ga, de, m1, m2, m3 = pos("gamma delta mu1 mu2 mu3")
d, eta, r, e = m2 - m1, m3 - m1, ga + m2, de + m3
YY = e * Z / ga                                                  # from z' = 0
J, q = r * YY, ga * de / (r * e)
Lam = J + m1 * X - de * Z                                        # from x' = 0
xd = Lam - m1 * X * p + de * Z * u - J * p * F
yd = J * p * F - r * YY * v
zd = ga * YY * v - e * Z * u
zero("equilibrium: delta z* = q J*", de * Z - q * J)
g = ga * X / Z
T = g + ga + d + e
th, ph, m = g / T, (ga + d) / T, m1 / T
eps = ((ga + d) * (de + eta) - ga * de) / T**2
w = 1 + d / ga
S0 = X + YY + w * Z
n_ = (X * p + YY * v + w * Z * u) / S0
zero("(1) n", n_ - (th * p + ph * u + e / T * v))
zero("(1) n'", (xd + yd + w * zd) / S0 + T * (m * (n_ - 1) + eps * (u - 1)))
zero("(1) u'", zd / Z + T * ((1 - th) * u + th * p - n_))
zero("1 - theta - phi - m = (delta+eta)/T", 1 - th - ph - m - (de + eta) / T)
zero("(1-theta-phi-m) sigma", (1 - th - ph - m) * ph / eps - (de + eta) * (ga + d) / ((ga + d) * (de + eta) - ga * de))
# step 1: city part, with F = sum_j beta_ij v_j / (c_i J_i)
city = ((1 - 1 / p) * xd + (1 - 1 / v) * yd) / J
zero("step 1, city", city - ((1 - q) * (1 - 1 / p) - m1 * X / J * (p - 1)**2 / p + q * (u - u / p) + F - v - p * F / v + 1))
vi, vj = pos("v_i v_j")
zero("step 1, edge (telescopes when row sums = column sums)",
     (vj - vi - p * vj / vi + 1) - (-h(p * vj / vi) - ln(p) + (vj - ln(vj)) - (vi - ln(vi))))
zero("step 1, split of -ln p", (1 - q) * (1 - 1 / p) + q * (u - u / p) - ln(p) + (1 - q) * h(1 / p) + q * (ln(p) - u + u / p))

# E with free symbols; branches of Phi are differentiated by sympy, not by hand
th, ph, m, ep, n = pos("theta phi m epsilon n")
f = sp.Function("f")
k = u * ln(u) - u + 1


def E(Phi):
    return ln(p) - u + u / p + sp.diff(Phi, u) * ((1 - th) * u + th * p - n) + sp.diff(Phi, n) * (m * (n - 1) + ep * (u - 1))


fu, D, f0, f1 = f(u), n - ep * f(u), *sp.symbols("f0 f1")
xi = th * p
sub = lambda t: t.subs(sp.Derivative(f(u), u), f1).subs(f(u), f0)
B = f1 * (u - ep * f0) - (u - 1) - m * f0
D0 = n - ep * f0
E2 = sub(E((n - 1 - ln(D)) / ep))
zero("step 2, E", E2 - (ln(p) - 1 + u / p - f1 + m * f0 + (B - xi * f1 * (u / p - 1)) / D0 + m / ep * (D0 - 1)**2 / D0))
C = 1 + (1 - th) / th * B - (ep * f1 + m) * f0
zero("step 2, end 1/D = 1/X", (ln(p) - 1 + u / p - f1 + m * f0 + (B - xi * f1 * (u / p - 1)) / xi) - (ln(p) - 1 + C / p + m * f0))
zero("step 2, B for u <= e^sigma", B.subs({f0: k, f1: ln(u)}) - k * (1 - ep * ln(u) - m))
A = pos("A")                                                       # A = e^sigma, sigma = phi/eps
s = ph / ep
zero("step 2, B for u >= e^sigma", B.subs(f1, s).subs(f0, s * u - A + 1) - ((1 - ph - m) * (s * u - A + 1) + A - u))
zero("step 2, last inequality", (1 - th) * ((1 - ph - m) * f0 - (u - A)) - th * (ph + m) * f0 - ((1 - th - ph - m) * f0 - (1 - th) * (u - A)))
E3 = E((n - 1 - ln(n)) / ep + k / n)
zero("step 3, E", E3 - (ln(p) - 1 + u / p - ln(u) + (k + xi * ln(u) * (1 - u / p)) / n + m / ep * (n - 1)**2 / n
                        + k / n**2 * (m * (1 - n) + ep * (1 - u))))
zero("step 3, end 1/n = 1/X", (ln(p) - 1 + u / p - ln(u) + (k + xi * ln(u) * (1 - u / p)) / xi) - (ln(p) - 1 + (1 - k) / p + k / (th * p)))
E4 = E((n - 1 - ln(n)) / ep + k)
R4 = ln(p) - u + u / p + ln(u) * ((1 - th) * u + xi - n) - (1 - 1 / n) * (1 - u)
zero("step 4, E", E4 - R4 - m / ep * (n - 1)**2 / n)
zero("step 4, derivative in n", sp.diff(R4, n) - (-ln(u) - (1 - u) / n**2))
a = R4.subs(n, xi)
zero("step 4, n = X", a - (ln(p) - 1 + u / p + (1 - th) * u * ln(u) + (1 - u) / xi))
zero("step 4, n = X, derivative in p", sp.diff(a, p) - (p - (u + (1 - u) / th)) / p**2)
zero("step 4, n = X, p = 1/theta", a.subs(p, 1 / th) - (-ln(th) - (1 - th) * u * (1 - ln(u))))
b4 = R4.subs(n, 1)
zero("step 4, n = 1, linear in theta", sp.diff(b4, th, 2))
zero("step 4, theta = 0", b4.subs(th, 0) - h(u / p) - k)
zero("step 4, theta = 1/p", b4.subs(th, 1 / p) - (ln(p) - (1 - 1 / p) * u * (1 - ln(u))))
c4 = b4.subs(th, 1)
zero("step 4, theta = 1, derivative in u", sp.diff(c4, u) - (1 - p) * (1 / p - 1 / u))
zero("step 4, theta = 1, u = p", c4.subs(u, p) - (1 - p + p * ln(p)))
zero("step 5, u = 1 (branch u < 1, n > 1)", E4.subs(u, 1) - h(1 / p) - m / ep * (n - 1)**2 / n)
zero("step 5, u = 1 (branch n < 1)", E3.subs(u, 1) - h(1 / p) - m / ep * (n - 1)**2 / n)
P6 = (u - 1 - ln(u)) / n
E6 = ln(p) - u + u / p + sp.diff(P6, u) * ((1 - th) * u + xi - n) + sp.diff(P6, n) * m * (n - 1)
X6 = xi / n
zero("step 6, E", E6 - ((1 - X6) * (h(u / p) + h(1 / u)) + X6 * h(1 / p) - (1 - 1 / n) * (u - 1) - m * (n - 1) * (u - 1 - ln(u)) / n**2))

# ---------- Model B: derived from numbers with births b N, then shares ----------
b, dd, mu, x, y, z, ff, N = pos("b d mu x y z f N")
Xd = b * N - mu * x * N + de * z * N - x * N * ff
Yd = x * N * ff - (ga + dd + mu) * y * N
Zd = ga * y * N - (de + mu) * z * N
Nd = b * N - mu * N * (x + y + z) - dd * y * N
one = lambda t: t.subs(x, 1 - y - z)
zero("B, N'", one(Xd + Yd + Zd - Nd))
zero("B, x'", one(Xd / N - x * Nd / N - (b * (1 - x) + de * z - x * ff + dd * x * y)))
zero("B, y'", one(Yd / N - y * Nd / N - (x * ff - (ga + dd + b) * y + dd * y**2)))
zero("B, z'", one(Zd / N - z * Nd / N - (ga * y - (de + b) * z + dd * y * z)))
ys, zs = pos("ys zs")
xs, e2 = 1 - ys - zs, de + b
g2 = (e2 - dd * ys) * zs / ys                                     # gamma from z' = 0
Js, lam = (g2 + dd + b - dd * ys) * ys, dd * ys / e2
P = (1 - ys * v - zs * u) / xs
x1, y1, z1 = xs * P, ys * v, zs * u
fx = b * (1 - x1) + de * z1 - Js * P * F + dd * x1 * y1
fy = Js * P * F - (g2 + dd + b) * y1 + dd * y1**2
fz = g2 * y1 - e2 * z1 + dd * y1 * z1
Vd = (1 - 1 / P) * fx + (1 - 1 / v) * fy + de * ys / e2 * (1 - 1 / u) * fz + lam * (u - 1) * fz
lp, lu = sp.symbols("lp lu")
H = lambda t, lt: t - 1 - lt
YB = (b * H(1 / P, -lp) + (b - dd * ys) * xs * H(P, lp) + lam * zs * (u - 1)**2 * (de + b - dd * y1)
      + de * zs * ((1 - x1) * (H(u / P, lu - lp) + H(1 / u, -lu)) + x1 * H(1 / P, -lp) - lam * y1 * (u - 1)**2 / u))
rest = sp.cancel(sp.together(Vd - (Js * (F - v - P * F / v + 1) + Js * lp) + YB))
zero("Theorem 2, V' = coupling - Y (coupling includes +J ln p)", rest)
K = pos("K")
mn = (b * h(1 / p) + K * h(u / p))
ps = (b + K * u) / (b + K)
zero("Theorem 2, stationary point in p", sp.diff(mn, p).subs(p, ps))
zero("Theorem 2, minimum", mn.subs(p, ps) - (-K * ln(u) + (b + K) * ln(ps)))
zero("Theorem 2, 1 - kappa(1-u)", ps - (1 - K / (b + K) * (1 - u)))

# linearisations (relative deviations ph, vh, uh, fh), done by differentiating the vector field
lamb, ph_, vh, uh, fh = sp.symbols("lamb ph vh uh fh")
t = sp.symbols("t")
gB = (e2 - dd * ys) * zs / ys
JB = (gB + dd + b - dd * ys) * ys
f_y = JB * (1 + t * ph_) * (1 + t * fh) - (gB + dd + b) * ys * (1 + t * vh) + dd * ys**2 * (1 + t * vh)**2
f_z = gB * ys * (1 + t * vh) - e2 * zs * (1 + t * uh) + dd * ys * zs * (1 + t * vh) * (1 + t * uh)
lin = lambda q: sp.diff(q, t).subs(t, 0)
EE, rho = e2 - dd * ys, JB / ys
us = sp.solve(lin(f_z) - lamb * zs * uh, uh)[0]
phs = -(ys * vh + zs * us) / xs
zero_rational("B linearised", (lamb * ys * vh - lin(f_y)).subs(ph_, phs) / ys
     - (vh * (lamb + rho - dd * ys + rho * ys / xs + rho * zs / xs * e2 / (lamb + EE)) - rho * fh))
# model C with its own symbol for e, so that the case a = 0 covers model I with three death rates
eC, rC = pos("e_C"), ga + dd + mu
yC = eC * Z / ga
JC, qC = rC * yC, ga * de / (rC * eC)
NC = X + yC + Z
LC = JC + mu * X - de * Z
cx = LC - mu * X * (1 + t * ph_) + de * Z * (1 + t * uh) - JC * (1 + t * ph_) * (1 + t * fh)
cy = JC * (1 + t * ph_) * (1 + t * fh) - rC * yC * (1 + t * vh)
cz = ga * yC * (1 + t * vh) - eC * Z * (1 + t * uh)
sol = sp.solve([lin(cx) - lamb * X * ph_, lin(cy) - lamb * yC * vh, lin(cz) - lamb * Z * uh], [ph_, vh, uh], dict=True)[0]
share = sol[vh] - (X * sol[ph_] + yC * sol[vh] + Z * sol[uh]) / NC
Fq, aC = JC / X, dd * yC / NC
den = (1 + lamb / rC) * (lamb + mu + Fq) - Fq * qC * eC / (lamb + eC)
zero_rational("C, gain H", (share / fh).subs(eC, de + mu) - ((lamb + mu + aC) / den).subs(eC, de + mu))
zero_rational("I, gain (a = 0)", sol[vh] / fh - (lamb + mu) / den)
zero_rational("C, F(1-q)", (Fq * (1 - qC) - (dd + mu + ga * mu / eC) * yC / X).subs(eC, de + mu))
om = pos("omega")
R, mF = pos("R M")                                                 # real part M - w^2/R with M = mu + F'
zero_rational("C, real part squared", (mF - om**2 / R)**2 - (mF**2 - 2 * mF * om**2 / R + om**4 / R**2))
# one city, model I (section 8)
W, x0, y0, z0 = pos("W x0 y0 z0")
N0, Nn, ee = x0 + y0 + z0, x + y + z, de + mu
L1, rr = mu * x0 - de * z0 + (W * x0) * y0, ga + dd + mu
rel = {ga: ee * z0 / y0}
dV = (y - y0) * (W * x - rr) / W + (Nn - N0) / dd * (-mu * (Nn - N0) - dd * (y - y0)) + (z - z0) / ga * (ga * (y - y0) - ee * (z - z0))
dV = dV.subs(W * x - rr, W * (x - x0))
zero_rational("one city, model I, quadratic function", dV + mu / dd * (Nn - N0)**2 + (y - y0)**2 + ee / ga * (z - z0)**2)
# control: a wrong formula must be noticed
bad = sp.simplify(E3 - (ln(p) - 1 + u / p - ln(u) + (k + xi * ln(u) * (1 - u / p)) / n + m / ep * (n - 1)**2 / n + k / n**2 * (m * (1 - n) - ep * (1 - u))))
print("control, sign error in step 3 detected:", bad != 0)
print(f"{sum(results)} of {len(results)} identities hold")

"""Exact checks (sympy) of every formula in SATZ.md.  Units there: Gamma = 1, a* + y* = 1, births absorbed.

Free symbols: al, ga, de > 0, nu >= 0, l = x*.  kappa follows from Gamma = 1.  g = sqrt(x/x*).
"""
import sympy as sp

al, ga, de, nu, l, g, M, th, rho = sp.symbols('alpha gamma delta nu l g M theta rho', positive=True)
lam, eps = sp.symbols('lambda epsilon')
m = al + ga
ka = m / ga - al                      # Gamma = ga (al + ka)/(al + ga) = 1
r, A, e_ = al + ka, nu + de, m + ka + de
D0, h, Z0 = m * (1 + de), A / (1 + de), (nu - 1) / (1 + de)
as_, ys, n, K = ga / m, al / m, nu * l, 1 + nu * l
R = (1 + de) / (A * l)                # R0 - 1
s, u = g**2, g**2 - 1
psi = (de * u + 2 * (g - 1)) / (1 + de)
N = (g + 1)**2 - g**2 / (1 + de)
T = 1 + K / de - l * u                # population minus x
ok = True


def check(name, expr):
    global ok
    good = sp.simplify(sp.together(expr)) == 0
    ok &= good
    print(('ok    ' if good else 'WRONG ') + name)


# equilibrium and R0
z = K / de
check('r a* = 1, r gamma = m, kappa - 1 = alpha (kappa - gamma)/m',
      sp.Matrix([r * as_ - 1, r * ga - m, ka - 1 - al * (ka - ga) / m]).norm()**2)
check('equilibrium: kappa a* + gamma y* + nu x* = delta z*', ka * as_ + ga * ys + nu * l - de * z)
check('R0 - 1 = (1 + delta)/(A x*), from x* + a* + y* + z* = population', (l + 1 + z) * de / A / l - 1 - R)

# linear part, xi from D(d/dt) xi = xh
D = lam**2 + e_ * lam + D0
Zt = (nu - ka) * lam + m * (nu - 1)   # zh = Zt(d/dt) xi
Yt = -al * (lam + A)                  # yh = Yt(d/dt) xi
check('z equation', lam * Zt - (ga - ka) * Yt - (nu - ka) * D + (ka + de) * Zt)
check('y equation', lam * Yt + al * (D + Zt) + m * Yt)
p, w = Zt - Z0 * D, Yt + ys * h * D
b1 = nu - ka - Z0 * e_
check('p = -Z0 xi\'\' + b1 xi\'', p - lam * (-Z0 * lam + b1))
b2 = (m * (1 - nu) - (ka - nu) * A) / (1 + de)
check('(1 + Z0) p + Z0 (m/alpha) w = b2 xi\'', (1 + Z0) * p + Z0 * w / ys - b2 * lam)
f_ = m + ka - 1
check('b1 e + Z0 D0 = -(nu - 1)((kappa - 1) + f^2/(1 + delta)) - (kappa - 1) e',
      b1 * e_ + Z0 * D0 + (nu - 1) * (ka - 1 + f_**2 / (1 + de)) + (ka - 1) * e_)
check('m (1 - nu) - (kappa - nu) A = (gamma - nu)(alpha + kappa - nu) - delta (kappa - nu)',
      m * (1 - nu) - (ka - nu) * A - (ga - nu) * (al + ka - nu) + de * (ka - nu))
x0, x1, x2, x3, a, b, E, D_ = sp.symbols('x0 x1 x2 x3 a b E D')
ddt = lambda F: sp.diff(F, x0) * x1 + sp.diff(F, x1) * x2 + sp.diff(F, x2) * x3
S = -(b + a * E) * x1**2 / 2 - a * D_ * x0 * x1 - b * D_ * x0**2 / 2
check('-xh (a xi\'\' + b xi\') = S\' - a xi\'\'^2 - (b e - a D0) xi\'^2',
      -(x2 + E * x1 + D_ * x0) * (a * x2 + b * x1) - ddt(S) + a * x2**2 + (b * E - a * D_) * x1**2)
P, q0 = sp.symbols('P q0')            # P = kappa - nu, q0 = m (1 - nu)
S = P * x1**2 / 2 + q0 * x0 * x1 + (E * q0 + D_ * P) * x0**2 / 2
check('-xh zh = S\' + ((kappa-nu) e - m(1-nu)) xi\'^2 + D0 m(1-nu) xi^2',
      (x2 + E * x1 + D_ * x0) * (P * x1 + q0 * x0) - ddt(S) - (E * P - q0) * x1**2 - D_ * q0 * x0**2)

e2 = x2**2 + D_**2 * x0**2 + 2 * D_ * x0 * x2 + E**2 * x1**2
xh2 = (x2 + E * x1 + D_ * x0)**2
check('xh^2 = (xi\'\' + D0 xi)^2 + e^2 xi\'^2 + (e xi\'^2 + e D0 xi^2)\'', xh2 - e2 - ddt(E * x1**2 + E * D_ * x0**2))
Sg = -(b + a * E) * x1**2 / 2 - a * D_ * x0 * x1 - b * D_ * x0**2 / 2
cc = b * E - a * D_
check('pair (mu, 0) with mu h/delta = c/e^2',
      ddt(Sg + cc / E**2 * (E * x1**2 + E * D_ * x0**2)) - (-(x2 + E * x1 + D_ * x0) * (a * x2 + b * x1) + cc / E**2 * xh2
      + a * x2**2 - cc / E**2 * (x2 + D_ * x0)**2))
rn = sp.sqrt(nu)
sub = {a: -Z0, b: b1, E: e_, D_: D0}
S0 = Sg + (E * x1**2 + E * D_ * x0**2) / (1 + de) + 2 * m * (1 - rn) * x0 * x1
Cst = (E**2 - 2 * D_ * (1 - rn)) / (1 + de) - cc
Q0 = (rn * x2 + D_ * x0)**2 / (1 + de) + Cst * x1**2
check('pair (delta/A, 0)', (ddt(S0) - (-(x2 + E * x1 + D_ * x0) * (a * x2 + b * x1) + xh2 / (1 + de) - Q0)).subs(sub))
check('its condition is (N)', Cst.subs(sub) - (nu * (f_**2 / (1 + de) - (1 - ka)) + ka * e_ - m * (1 - 2 * rn)))
check('mu h/delta = 1/(1+delta) means mu = delta/A', de / A * h / de - 1 / (1 + de))

# V'/B from the model equations: a = (1-th) M, y = th M
aa, yy = (1 - th) * M, th * M
ea, v = aa / as_, yy / ys
zz = T - M
zeta = de * zz - K
xh, zh, yh = l * u, zz - z, yy - ys
P0, W0 = zh - Z0 * xh, yh + ys * h * xh
for q in (0, 1):
    # q = share of stage 2; J* = r a* = 1
    J = s * ((1 - q) * ea + q * v)
    da, dy, dx = J - r * aa, al * aa - ga * yy, de * zz - nu * l * s - J
    V0 = (1 - 1 / ea) * da + q * (1 / (al * as_)) * (1 - 1 / v) * dy
    lin = V0 + psi * dx
    ro = v / ea
    E = (1 - q) * (ea * (u - s * psi) + psi - u) + q * (v * (u - s * psi) + 2 + psi - s * ro - 1 / ro) \
        + psi * (zeta - n * u)
    check(f'V0\' + psi x\' equals the formula, q = {q}', lin - E)
    if q == 0:
        E0 = E
    else:
        E1 = E
rr = v / ea
sig = 1 - u / R
E1r = E1 + s * rr + 1 / rr            # without the ratio terms, then affine in M
for name, F in (('E0', E0), ('E1 + s rho + 1/rho', E1r)):
    check(f'{name} affine in M', sp.diff(F, M, 2))
check('M = 0: zeta + 1 - n u = (1+delta) sigma', (1 + zeta - n * u - (1 + de) * sig).subs(M, 0))
check('M = 0: p = sigma, w = -y* sigma', ((P0 - sig)**2 + (W0 + ys * sig)**2).subs(M, 0))
th1 = lambda om: (1 + om) * P0 + om * W0 / ys
om = sp.symbols('omega')
check('E1 at M = 0, any omega: 2(g-1) sigma + 2 - s rho - 1/rho',
      (E1r - de * u * th1(om)).subs(M, 0) - 2 - 2 * sig * (g - 1))
check('E0 at M = 0 with p: -(g-1)^2 - 2(g-1)u/R', (E0 - de * u * P0).subs(M, 0) + (g - 1)**2 + 2 * (g - 1) * u / R)
check('-delta u p + mu u^2/R with mu = -delta Z0/h is -delta u zh', -de * u * P0 - de * Z0 / h * u**2 / R + de * u * zh)
check('p-version minus z-version = delta Z0 x* u^2 * (-1)', (-de * u * P0) - (-de * u * zh) - de * Z0 * l * u**2)
check('delta Z0 x* = n - 1/R', de * Z0 * l - n + 1 / R)
check('-delta Z0 x* R = (1-nu) delta/A', -de * Z0 * l * R - (1 - nu) * de / A)
check('E0 at M = T with z: -(e+n)(g-1)^2 N', (E0 - de * u * zh + (ea + n) * (g - 1)**2 * N).subs(M, T))
tt = nu / A
beta = ((g + 1)**2 - tt * g**2) / R
check('n N - (n - 1/R)(g+1)^2 = beta', n * N - (n - 1 / R) * (g + 1)**2 - beta)
check('E0 at M = T with p', (E0 - de * u * P0 + (ea * N + beta) * (g - 1)**2).subs(M, T))
check('E1 at M = T, any omega', (E1r - de * u * th1(om) + (v * N + beta - 1) * (g - 1)**2 - 2 * g
                                 + om * de * u * (v - T)).subs(M, T))
XX = 1 - (1 - tt) * u / R + tt / R
check('T = (1+delta) X/delta', T - (1 + de) * XX / de)
check('N T = X((g+1)^2 + (2g+1)/delta)', N * T - XX * ((g + 1)**2 + (2 * g + 1) / de))
Xs = sp.symbols('X')
quad = sp.Poly(sp.expand(Xs * (rho**2 * u**2 - rho * (g - 1)**2) + (1 - g * rho)**2), rho)
check('lemma: discriminant in rho = -X (g-1)^2 (4(g+1)^2 - 4g - X(g-1)^2)',
      quad.discriminant() + Xs * (g - 1)**2 * (4 * (g + 1)**2 - 4 * g - Xs * (g - 1)**2))
mu_ = sp.symbols('mu')
lamb = u / R
check('X - c = (1-mu)(g+1)^2/R - lambda', XX - (1 - ((g + 1)**2 * (1 - mu_) - tt * g**2) / R)
      - ((1 - mu_) * (g + 1)**2 / R - lamb))
check('L/(g-1)^2 - 1 with rho = 1 + eps', (g * (1 + eps) - 1)**2 / ((1 + eps) * (g - 1)**2) - 1
      - eps * ((g + 1) / (g - 1) + g**2 * eps / (g - 1)**2) / (1 + eps))
bad = sp.simplify(N - (2 * g + 1)) == 0
print('control (a false identity is rejected):', not bad)
print('ALL OK' if ok and not bad else 'FAILED')

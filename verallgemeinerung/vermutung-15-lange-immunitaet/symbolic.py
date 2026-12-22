"""Exact checks (sympy, rational arithmetic) of the identities and one-variable inequalities in SATZ.md.

In step 3 the symbol A is the number K = 1 + n of SATZ.md, B1/B2/D1/D2 and (A) are named there.
"""
import sympy as sp

OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(('ok    ' if cond else 'FAILED'), name)


def zero(e):
    return sp.expand(sp.fraction(sp.together(sp.sympify(e)))[0]) == 0


# ---- step 0: births absorbed ------------------------------------------------------------------------------------
al, ka, ga, de, mu, nu, x, a, y, J = sp.symbols('alpha kappa gamma delta mu nu x a y J', positive=True)
lam = de / (de + mu)
X_, A_, Y_ = lam * x, lam * a, lam * y
dx = mu - J - (mu + nu) * x + de * (1 - x - a - y)
da, dy = J - (al + ka + mu) * a, al * a - (ga + mu) * y
check('births: x equation', zero(lam * dx - (de * (1 - X_ - A_ - Y_) - (nu + mu) * X_ - lam * J)))
check('births: a and y equation', zero(lam * da - (lam * J - (al + ka + mu) * A_)) and zero(lam * dy - (al * A_ - (ga + mu) * Y_)))

# ---- step 1: derivative of G(x) + V0 -----------------------------------------------------------------------------
s, e, rho, q, B, phi = sp.symbols('s e rho q B phi', positive=True)
v = rho * e
Jn = B * s * ((1 - q) * e + q * v)
main = (1 - 1 / s) * (phi - Jn) + (1 - 1 / e) * (Jn - B * e) + q * B * (1 - 1 / v) * (e - v)
check('(1) derivative of G(x)+V0', zero(main - ((1 - 1 / s) * (phi - B) - B * ((1 - q) * (s + 1 / s - 2) + q * (s * rho + 1 / rho + 1 / s - 3)))))
yy, rr = sp.symbols('Y R', positive=True)          # Y = sqrt(s), R = sqrt(rho)
psi = 2 * yy + 1 / yy**2 - 3
check('(2) both brackets >= psi(s)', zero(yy**2 + 1 / yy**2 - 2 - psi - (yy - 1)**2)
      and zero(yy**2 * rr**2 + 1 / rr**2 + 1 / yy**2 - 3 - psi - (yy * rr - 1 / rr)**2))

# ---- step 2: storage function, units Gamma = 1 -------------------------------------------------------------------
m, w, gam = sp.symbols('m omega g', positive=True)
alp = m - gam
kap = m / gam - alp                                  # Gamma = g (alpha + kappa)/(alpha + g) = 1
be, D = 1 - kap, nu - kap
check('beta = alpha (gamma - kappa)/m', zero(be - alp * (gam - kap) / m))
M = sp.Matrix([[-(kap + de), gam - kap], [-alp, -m]])
G = sp.Matrix([D, -alp])
L = sp.Symbol('L')


def d(z):
    return z**2 + (m + kap + de) * z + m * (1 + de)


N_ = L * sp.eye(2) - M
check('transfer function x -> z', zero(N_.det() - d(L)) and zero((N_.adjugate() * G)[0] - (D * L - m * (1 - nu))))
p, u = sp.symbols('p u', positive=True)
n_re, n_im = -m * (1 - nu), D * w
d_re, d_im = m * (1 + de) - w**2, (m + kap + de) * w
lhs = p * (d_re**2 + d_im**2) - (n_re * d_re + n_im * d_im) - (n_re**2 + n_im**2)
sig, b = (m + kap + de)**2 / m, be + D * (nu + de) / m
rhs = m**2 * (p * ((1 + de - u)**2 + sig * u) - b * u + (1 - nu) * (nu + de))
check('(5) frequency condition', zero(lhs - rhs.subs(u, w**2 / m)))
ab = kap - nu                                        # kappa > gamma: explicit form
gg = (kap - gam) / (ab * (m + nu + de) - alp * (kap - gam))
zz, yh, xh = sp.symbols('zh yh xh')
aa, cc = (1 + alp * gg) / ab, ab * gg / alp
dz, dyh = (gam - kap) * yh + D * xh - (kap + de) * zz, -alp * (xh + zz) - m * yh
S1d = (aa * zz - gg * yh) * dz + (-gg * zz + cc * yh) * dyh
want = -xh * zz - (1 + (1 + alp * gg) * (nu + de) / ab) * zz**2 - gg * (m * (1 - nu) / alp) * yh**2
check('(6) explicit form for kappa > gamma', zero(S1d - want))

# ---- step 3: the function F ---------------------------------------------------------------------------------------
A, t, dl, eps = sp.symbols('A t delta_ epsilon', positive=True)
n = A - 1
S = yy**2
r = S - 1
PH = (1 + 2 * yy) / (1 + yy)**2


def F(Z):
    return Z * r * (1 / S - eps) - n * r**2 / S - psi + eps * (p * t * r**2 - Z**2 / t)


check('psi = (s-1)^2 Phi/s', zero(psi - r**2 * PH / S))
check('(8) vertex value', zero(F(t * r * (1 / S - eps) / (2 * eps)) * S / r**2 - (t * (1 - eps * S)**2 / (4 * eps * S) + eps * p * t * S - n - PH)))
epv = (1 + A) * t / (A**2 + A * t - p * t**2)
check('(9) value at Z = -A', zero((F(-A) - (-2 * yy + S * (eps * A - n - eps * p * t * (2 - S)))).subs(eps, epv)))
check('    2 + n - eps A = eps (A^2/t - p t)', zero((2 + n - eps * A - eps * (A**2 / t - p * t)).subs(eps, epv)))
check('(10) value at Z = delta - t r', zero(F(dl - t * r) * S / r - (dl * (1 + eps * S) + eps * p * t * r * S - (t + n + PH) * r - eps * dl**2 * S / (t * r))))
vv = sp.Symbol('v', positive=True)                    # v = delta/(s-1)
left = vv * (1 + eps * (1 + dl / vv)) - eps * vv**2 * (1 + dl / vv) / t
check('     rewritten with v', zero(left - (vv + eps * (vv + dl) * (1 - vv / t))))
check('Phi above its tangent (7-s)/8', zero(PH - (7 - S) / 8 - (1 - yy)**2 * (1 + 4 * yy + yy**2) / (8 * (1 + yy)**2)))
check('dPhi/ds = -(1+sqrt s)^-3', zero(sp.diff(PH, yy) / (2 * yy) + (1 + yy)**-3))

# ---- step 3, continued: one-variable inequalities at A = 1, delta = 1/6 --------------------------------------------------------
R = sp.Rational


def positive(expr, lo, hi):
    """expr > 0 on [lo, hi]: exact root count (Sturm) of numerator and denominator, and the sign at the midpoint"""
    num, den = [sp.Poly(sp.expand(f), t) for f in sp.fraction(sp.cancel(sp.together(expr)))]
    if den.count_roots(lo, hi) or num.count_roots(lo, hi):
        return False
    c = (lo + hi) / 2
    return num.eval(c) / den.eval(c) > 0


def parts(h, k):
    mm = 1 + t - k
    ee = 2 * t / mm
    B1 = t * (1 - ee)**2 / (4 * ee) + ee * h
    sb = 1 + R(1, 3) / t
    B2 = t * (1 - ee * sb)**2 / (4 * ee * sb) + ee * h * sb
    D1 = t / 2 + ee * (t / 2 + R(1, 6)) / 2 + ee * h * (1 + R(2, 3) / t)
    D2 = t / 4 + R(3, 4) * ee * (t / 4 + R(1, 6)) + ee * h * (1 + R(7, 6) / t)
    return B1, B2, D1, D2


def tangent(s_):
    return (7 - s_) / 8


def low(s_):
    return R(3, 2) / (1 + s_)


sb, s1, s2 = 1 + R(1, 3) / t, 1 + R(2, 3) / t, 1 + R(7, 6) / t
B1, B2, _, _ = parts(sp.Integer(0), sp.Integer(0))
check('p = 0: (B1) on [0,7]', positive(R(3, 4) - B1, R(0), R(7)))
check('p = 0: (B2) on [1/14,7]', positive(tangent(sb) - B2, R(1, 14), R(7)))
pieces = [('p = 1/3', t / 3, t**2 / 3, R(0), R(1)), ('pt = 1/3', R(1, 3), t / 3, R(1), R(4, 3)),
          ('pt^2 = 4/9', R(4, 9) / t, R(4, 9), R(4, 3), R(3, 2))]
for name, h, k, lo, hi in pieces:
    B1, B2, D1, D2 = parts(h, k)
    check(f'{name}: (B1) on [{lo},{hi}]', positive(R(3, 4) - B1, lo, hi))
    check(f'{name}: (B2) on [{max(lo, R(1, 14))},{hi}]', positive(tangent(sb) - B2, max(lo, R(1, 14)), hi))
    if lo == 0:
        check(f'{name}: (D1), (D2), divided by t, on [0,1/4]', positive((t + low(s1) - D1) / t, R(0), R(1, 4)) and positive((t + low(s2) - D2) / t, R(0), R(1, 4)))
        lo = R(1, 4)
    check(f'{name}: (D1), (D2) on [{lo},{hi}]', positive(t + tangent(s1) - D1, lo, hi) and positive(t + tangent(s2) - D2, lo, hi))


def g(Y):
    return (1 - Y)**4 * (1 + 4 * Y + Y**2) / 8


check('(A) s0 = 1/5, t <= 4', sp.N(g(1 / sp.sqrt(5)) - R(2, 5) / sp.sqrt(5)**3, 30) < 0)
check('(A) s0 = 1/4, t > 4', g(R(1, 2)) < R(1, 8) * R(1, 4))
print('all ok' if all(OK) else 'SOMETHING FAILED', len(OK), 'checks')

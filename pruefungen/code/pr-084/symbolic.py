"""Reviewer's exact re-derivation of the identities in PR 84, starting from the four model equations with births.

Written from the text of SATZ.md, not from the author's symbolic.py.  Needs sympy.
"""
import sympy as sp

count = 0


def zero(name, e):
    global count
    num = sp.fraction(sp.together(e))[0]
    ok = sp.expand(num) == 0
    print('ok    ' if ok else 'FAILED', name)
    assert ok, name
    count += 1


al, ga, de, nu, mu = sp.symbols('alpha gamma delta nu mu', positive=True)
ka = sp.symbols('kappa', positive=True)
x, a, y, xs, bA, bI, lam_ = sp.symbols('x a y xs bA bI lam', positive=True)

# ---- original model: equilibrium, R0, reduction to mu = 0 --------------------------------------------------------
A, r, g = mu + nu + de, al + ka + mu, ga + mu
T, G = (r + de + de * al / g) / A, 1 + (al + ka - nu) / g
X0 = (mu + de) / A
as_ = (X0 - xs) / T
ys = al * as_ / g
J = x * (bA * a + bI * y)
R = 1 - x - a - y
dx, da, dy = mu - J - (mu + nu) * x + de * R, J - r * a, al * a - g * y
Rs = 1 - xs - as_ - ys
Js = r * as_
zero('equilibrium: x equation', mu - Js - (mu + nu) * xs + de * Rs)
zero('equilibrium: y equation', al * as_ - g * ys)
R0, Gam = X0 / xs, g * r / (al + g)
lam = de / (de + mu)
k1, g1, n1 = ka + mu, ga + mu, nu + mu
X, Y_, Z_ = lam * x, lam * y, 1 - lam * (x + a + y)
zero('births: x', lam * dx - (de * Z_ - n1 * X - lam * J))
zero('births: a', lam * da - (lam * J - (al + k1) * lam * a))
zero('births: y', lam * dy - (al * lam * a - g1 * Y_))
zero('births: J keeps its form with beta/lam', lam * J - X * (bA / lam * lam * a + bI / lam * Y_))
zero('births: R0 unchanged', (bA + al * bI / g) * (mu + de) / (r * A) - (bA / lam + al * bI / lam / g1) * de / ((al + k1) * (n1 + de)))
zero('births: T unchanged', T - (al + k1 + de + de * al / g1) / (n1 + de))
zero('births: G unchanged', G - (1 + (al + k1 - n1) / g1))

# ---- scaled quantities and condition (0) --------------------------------------------------------------------------
Ns = lam * (as_ + ys)                                   # population unit
ell = lam * xs / Ns
d_, n_, al_, g_, k_ = de / Gam, n1 / Gam, al / Gam, g1 / Gam, k1 / Gam
m_ = al_ + g_
zero('a* = gamma/m', lam * as_ / Ns - g_ / m_)
zero('r a* = 1', (al_ + k_) * lam * as_ / Ns - 1)
zero('r gamma = m', (al_ + k_) * g_ - m_)
zero('delta z* = nu l + 1', d_ * (1 - lam * (xs + as_ + ys)) / Ns - n_ * ell - 1)
zero('R0 - 1 = (1 + delta)/(n + t)', R0 - 1 - (1 + d_) / ((n_ + d_) * ell))
zero('(1 + delta)(1 + G/T) is the right side of (0)', (1 + d_) * (1 + G / T) - (1 + d_ + (n_ + d_) * (1 + (k_ - n_) / m_)))
zero('gap in G: g G = alpha + kappa + gamma + mu - nu', g * G - (al + ka + ga + mu - nu))
zero('Gamma <= g iff kappa <= gamma', g - Gam - g * (ga - ka) / (al + g))
zero('r - Gamma = alpha r/(alpha + g)', r - Gam - al * r / (al + g))
zero('1/Gamma = mean infectious time', 1 / Gam - (1 / r + al / r / g))

# ---- from here on mu = 0, Gamma = 1, a* + y* = 1 -------------------------------------------------------------------
l, q = sp.symbols('l q', positive=True)
kk = (al + ga) / ga - al                                 # Gamma = 1
m = al + ga
s, e, rh, zh = sp.symbols('s e rho zh')
a0, y0 = ga / m, al / m
xx, aa, yy = l * s, a0 * e, y0 * rh * e
z0 = (nu * l + 1) / de
jj = s * ((1 - q) * e + q * rh * e)
d1 = de * (z0 + zh) - nu * xx - jj
d2 = jj - (al + kk) * aa
d3 = al * aa - ga * yy
phi = de * zh - nu * (xx - l)
V1 = (1 - 1 / s) * d1 + (1 - 1 / e) * d2 + q / (al * a0) * (1 - y0 / yy) * d3
zero('(1)', V1 - ((1 - 1 / s) * phi - (1 - q) * (s + 1 / s - 2) - q * (s * rh + 1 / rh + 1 / s - 3)))
S, P = sp.symbols('S P', positive=True)                  # sqrt(s), sqrt(rho)
psi = 2 * S + 1 / S**2 - 3
zero('(2) q = 0 bracket', S**2 + 1 / S**2 - 2 - psi - (S - 1)**2)
zero('(2) q = 1 bracket', S**2 * P**2 + 1 / P**2 + 1 / S**2 - 3 - psi - (S * P - 1 / P)**2)

xh, yh = sp.symbols('xh yh')
ah = -xh - yh - zh
Dz = nu * xh + kk * ah + ga * yh - de * zh
Dy = al * ah - ga * yh
zero('(3) z', Dz - ((ga - kk) * yh + (nu - kk) * xh - (kk + de) * zh))
zero('(3) y', Dy - (-al * (xh + zh) - m * yh))
zero('1 - kappa', 1 - kk - al * (ga - kk) / m)
zero('(m - kappa)^2 - 4 m (1 - kappa) is a square', (m - kk)**2 - 4 * m * (1 - kk) - (al - (ga - kk))**2)

# (5), derived from the 2x2 system by solving it at frequency w with input xh = 1
w, p, u = sp.symbols('w p u', positive=True)
H = sp.solve([sp.I * w * zh - Dz.subs(xh, 1), sp.I * w * yh - Dy.subs(xh, 1)], [zh, yh], dict=True)[0][zh]
num, den = sp.fraction(sp.together(H))
cj = lambda f: sp.expand(f).subs(sp.I, -sp.I)
expr = p * den * cj(den) - num * cj(num) - (num * cj(den) + cj(num) * den) / 2      # |den|^2 (p - |H|^2 - Re H)
D = (sp.I * w)**2 + (m + kk + de) * sp.I * w + m * (1 + de)
f2 = sp.cancel(sp.expand(den * cj(den)) / sp.expand(D * cj(D)))                      # common factor
b = 1 - kk + (nu - kk) * (nu + de) / m
five = p * ((1 + de - u)**2 + (m + kk + de)**2 / m * u) - b * u + (1 - nu) * (nu + de)
zero('(5)', expr - f2 * m**2 * five.subs(u, w**2 / m))

c2 = (kk - ga) / ((kk - nu) * (m + nu + de) - al * (kk - ga))
c1, c3 = (1 + al * c2) / (kk - nu), (kk - nu) * c2 / al
S1 = c1 * zh**2 / 2 - c2 * zh * yh + c3 * yh**2 / 2
zero('(6)', sp.diff(S1, zh) * Dz + sp.diff(S1, yh) * Dy
     - (-xh * zh - (1 + (1 + al * c2) * (nu + de) / (kk - nu)) * zh**2 - c2 * m * (1 - nu) / al * yh**2))

# ---- step 3 ------------------------------------------------------------------------------------------------------
K, t, ep, Z, v, dd = sp.symbols('K t epsilon Z v d', positive=True)
n = K - 1
N = K**2 + K * t - p * t**2
E = t * (1 + K) / N
Ph = (1 + 2 * S) / (1 + S)**2
s = S**2
bound = (1 - 1 / s) * (Z - n * (s - 1)) - psi + dd * ep / l * (p * (l * (s - 1))**2 - (Z / dd)**2 - l * (s - 1) * Z / dd)
F = Z * (s - 1) * (1 / s - ep) - n * (s - 1)**2 / s - psi + ep * (p * t * (s - 1)**2 - Z**2 / t)
zero('(7) from (2) and (4), l = t/delta', (bound - F).subs(l, t / dd))
zero('psi = (s-1)^2 Phi/s', psi - (s - 1)**2 * Ph / s)
Zv = sp.solve(sp.diff(F, Z), Z)[0]
zero('vertex', Zv - t * (s - 1) * (1 / s - ep) / (2 * ep))
L = t * (1 - ep * s)**2 / (4 * ep * s) + ep * p * t * s
zero('(8)', F.subs(Z, Zv) * s / (s - 1)**2 - (L - n - Ph))
zero('L convex: L = t/(4 eps s) - t/2 + eps s (t/4 + h)', L - (t / (4 * ep * s) - t / 2 + ep * s * (t / 4 + p * t)))
c = E * K**2 / t
zero('(9)', F.subs(Z, -K).subs(ep, E) - (-2 * S + s * (2 - c - E * p * t * (1 - s))))
zero('equation for s0', (Zv + K).subs(ep, E) * 2 * E / t * s * N / ((1 + K) * (1 - s))
     - (s / (1 - s) * (2 * K + t * (1 - s)) - N / (1 + K)))
sv = 1 + dd / v
Phi_ = sp.Symbol('Phi_')
Fs = lambda z_, s_: z_ * (s_ - 1) * (1 / s_ - ep) - n * (s_ - 1)**2 / s_ - (s_ - 1)**2 * Phi_ / s_ + ep * (p * t * (s_ - 1)**2 - z_**2 / t)
zero('(10)', Fs(dd - t * (sv - 1), sv) * sv / (sv - 1) * v / dd
     - (v + ep * (v + dd) * (1 - v / t) + ep * p * t * sv - (t + n + Phi_)))
zero('vertex above the upper end', Zv - (dd - t * (s - 1)) - (t * (s - 1) * (1 + 1 / (ep * s)) / 2 - dd))
zero('d/dK N/(1+K)', sp.diff(N / (1 + K), K) - (1 + (t + p * t**2 - 1) / (1 + K)**2))
L1 = L.subs(ep, E).subs(K, 1)
zero('dL/dp at K = 1', sp.diff(L1, p) - t**2 * (-1 / (8 * s) + 2 * s * (1 + t / 2)**2 / N.subs(K, 1)**2))
zero('Phi minus tangent', Ph - (7 - s) / 8 - (1 - S)**2 * (1 + 4 * S + S**2) / (8 * (1 + S)**2))
zero('dPhi/ds', sp.diff(Ph, S) / (2 * S) + (1 + S)**-3)
print('all', count, 'identities confirmed')

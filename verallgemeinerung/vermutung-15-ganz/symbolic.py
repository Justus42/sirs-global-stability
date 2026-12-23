"""Exact checks (sympy) of the formulas in SATZ.md.  Units: Gamma = 1, a* + y* = 1, births absorbed.

Free symbols: r = alpha + kappa > 1, kappa, delta, nu, l = x*; gamma = (r - kappa)/(r - 1) is Gamma = 1.
States: u = x/x* - 1, e = a/a*, v = y/y*.  Every line prints ok or WRONG; the exit code counts errors.
"""
import sys

import sympy as sp

r, ka, de, nu, l = sp.symbols('r kappa delta nu l', positive=True)
u, e, v, g, X1, X2, X3 = sp.symbols('u e v g xi0 xi1 xi2')
al, ga = r - ka, (r - ka) / (r - 1)
m, B, Si, A = al + ga, 1 - ka, al + ga + ka, nu + de
D1, D0, h, Z0 = Si + de, m * (1 + de), A / (1 + de), (nu - 1) / (1 + de)
k, n1, P, th, f = nu - ka, nu - 1, 1 / (h * l), nu / A, Si - 1
as_, ys, zs = ga / m, al / m, (1 + nu * l) / de
bad = 0


def check(name, expr):
    global bad
    good = sp.simplify(sp.together(expr)) == 0
    bad += not good
    print(('ok    ' if good else 'WRONG ') + name, flush=True)


# ---------- notation
check('Gamma = 1, r a* = 1, alpha a* = gamma y* = 1 - kappa/r, m = r gamma',
      abs(ga * r / m - 1) + abs(r * as_ - 1) + abs(al * as_ - ga * ys) + abs(al * as_ - 1 + ka / r) + abs(m - r * ga))
check('f = Sigma - 1 = m - B, D1 = m - B + 1 + delta', abs(f - (m - B)) + abs(D1 - (m - B + 1 + de)))

# ---------- linear part: x^ = xi2 + D1 xi1 + D0 xi0, xi0' = xi1, xi1' = xi2
xh = X2 + D1 * X1 + D0 * X3                      # X3 plays xi, X1 = xi', X2 = xi''
zh, yh = k * X1 + m * n1 * X3, -al * (X1 + A * X3)
ah = -(xh + zh + yh)


def ddt(S):
    return sp.diff(S, X3) * X1 + sp.diff(S, X1) * X2


b1 = k - Z0 * D1
c1, N = b1 * D1 + Z0 * D0, A * D1 - D0
p, Delta = zh - Z0 * xh, yh / ys + zh + xh       # Delta = v - M
Sab = lambda a, b: -(b + a * D1) * X1**2 / 2 - a * D0 * X3 * X1 - b * D0 * X3**2 / 2
check('p = -Z0 xi2 + b1 xi1', p + Z0 * X2 - b1 * X1)
check('v - M = xi2 + A xi1', Delta - X2 - A * X1)
check('-a^ = xi2 + (A + gamma) xi1 + gamma A xi', -ah - X2 - (A + ga) * X1 - ga * A * X3)
a_, b_ = sp.symbols('a b')
check("(4)  S_ab' = -x^(a xi2 + b xi1) + a xi2^2 + (b D1 - a D0) xi1^2",
      ddt(Sab(a_, b_)) + xh * (a_ * X2 + b_ * X1) - a_ * X2**2 - (b_ * D1 - a_ * D0) * X1**2)
j = sp.symbols('j')
check("beta form: S' = -x^(p - j(v-M)) - (Z0+j) xi2^2 - (jN - c1) xi1^2",
      ddt(Sab(-Z0 - j, b1 - j * A)) + xh * (p - j * Delta) + (Z0 + j) * X2**2 + (j * N - c1) * X1**2)
check('N = m(nu-1) + A(kappa+delta)', N - m * n1 - A * (ka + de))
check('(1+delta) b1 = B(1+delta) - (nu-1) f', (1 + de) * b1 - B * (1 + de) + n1 * f)
check('c1 = B N/(1+delta) + m b1', c1 - B * N / (1 + de) - m * b1)
check('(1+delta) c1 = (nu-1)(B(1+delta) - f^2) + B(1+delta) D1', (1 + de) * c1 - n1 * (B * (1 + de) - f**2) - B * (1 + de) * D1)
check('c1 = B(D1 + nu - 1) + (1-nu) f^2/(1+delta)', c1 - B * (D1 + n1) + n1 * f**2 / (1 + de))
g1 = A + ga
Z = (g1 + D1) * X1**2 / 2 + (ga * A + D0) * X3 * X1 + (D1 * ga * A + D0 * g1) * X3**2 / 2
pos = g1 * D1 - D0 - ga * A
check("psi = 0, q = 0: -x^ a^ = Z' + xi2^2 + pos xi1^2 + gamma A D0 xi^2",
      -xh * ah - ddt(Z) - X2**2 - pos * X1**2 - ga * A * D0 * X3**2)
check('    pos = nu(r+delta) + delta(kappa+delta) + gamma kappa + m(gamma-1)',
      pos - nu * (r + de) - de * (ka + de) - ga * ka - m * (ga - 1))
L2 = sp.symbols('L2')
q1 = k * (ka + de) + m * B
Sd = L2 * (k * X1**2 / 2 + (k * D0 + D1 * m * n1) * X3**2 / 2 + m * n1 * X3 * X1) - k * m * n1 * X3**2
check("disc, nu >= 1: S' = -z^(z^ - L2 x^) - [L2 q1 - k^2] xi1^2 - m(nu-1)[L2 D0 - m(nu-1)] xi^2",
      ddt(Sd) + zh * (zh - L2 * xh) + (L2 * q1 - k**2) * X1**2 + m * n1 * (L2 * D0 - m * n1) * X3**2)
bt = sp.symbols('beta')
Sd1 = -de * bt * h * Sab(-Z0, b1) + de**2 * Z0 * b1 * X1**2
check("disc, nu < 1: S' = -dp(dp - beta h x^) - d(-Z0)[beta h - d(-Z0)] xi2^2 - [beta h d c1 - d^2 b1^2] xi1^2",
      ddt(Sd1) + de * p * (de * p - bt * h * xh) - de * Z0 * (bt * h + de * Z0) * X2**2 + (bt * h * de * c1 - de**2 * b1**2) * X1**2)

# ---------- states.  z from x + a + y + z = population
aS, yS, xS = as_ * (e - 1), ys * (v - 1), l * u
zS = -xS - aS - yS
M, s = as_ * e + ys * v, 1 + u
Y = 1 + de * zS - nu * xS
rho = v / e
dz = ka * aS + ga * yS + nu * xS - de * zS
dy = al * aS - ga * yS
pS = zS - Z0 * xS
check('Y - 1 = delta p - u/P', Y - 1 - de * pS + u / P)
check('p = 1 - u/P - M', pS - (1 - u / P - M))
check('delta M = (1+delta)(1 - u/P) - Y', de * M - (1 + de) * (1 - u / P) + Y)
for q, name in ((0, 'E0'), (1, 'E1')):
    psi = sp.symbols('psi')
    J = s * (e if q == 0 else v)                 # new infections, unit r a* = 1
    da, dY = J - r * as_ * e, al * as_ * e - ga * ys * v
    dX = -J - nu * l * s + de * (zs + zS)
    V1 = (1 - 1 / e) * da + psi * dX
    if q:
        V1 += (1 - 1 / v) * dY / (al * as_)
        E = v * (u - s * psi) + 2 - s * rho - 1 / rho + psi * Y
    else:
        E = e * (u - s * psi) - u + psi * Y
    check(f"{name} from the vector field, without S", V1 - E)

# psi = 0, q = 1
T, G = r * (1 + de) / A, 1 + (r - nu) / ga
tau = T / P
U, vh = tau * u + e - 1, v - 1
check('U = -r(z^ + y^)', U + r * (zS + yS))
kk = sp.symbols('k')
W = U + (G - 1) * vh
dW, dvh = -r * (dz + dy) + (G - 1) * dy / ys, dy / ys
S1p = kk * W * dW / (tau * A) + vh * dvh / (tau * ga)
check("psi = 0, q = 1: S1' = -u v^ - [k(U+(T-1)v^)(U+(G-1)v^) - v^(U-v^)]/tau",
      S1p + u * vh + (kk * (U + (T - 1) * vh) * (U + (G - 1) * vh) - vh * (U - vh)) / tau)
check('T - G = [(gamma-nu)(r-nu) + delta(nu-kappa)]/(A gamma)', T - G - ((ga - nu) * (r - nu) + de * (nu - ka)) / (A * ga))

# corner, small R0
D = de * zS - nu * xS
fh = ka * as_ * (e - 1) + ga * ys * (v - 1)
eta = h / nu
check("corner: E1 = 2 - s rho - 1/rho + u f - v u^2 + eta P D(f^ - D)",
      v * (u - s * u) + 2 - s * rho - 1 / rho + u * Y + de / (nu * l) * zS * dz - (2 - s * rho - 1 / rho + u * (1 + fh) - v * u**2 + eta * P * D * (fh - D)))
check('corner: D = -(1+delta)u/P - delta(M-1), f^ - (M-1) = (a* - kappa/r)(v - e), eta(1+delta) = 1 + delta/nu',
      abs(D + (1 + de) * u / P + de * (M - 1)) + abs(fh - (M - 1) - (as_ - ka / r) * (v - e)) + abs(eta * (1 + de) - 1 - de / nu))

w_, Mh = -u, M - 1
check('corner (A): -E1 = u(rho-1) + (rho-1)^2/rho + v u^2 + (delta/nu) u f^ + eta P (D^2 + delta (M-1) f^)',
      s * rho + 1 / rho - 2 - u * (1 + fh) + v * u**2 + eta * P * D * (D - fh)
      - (u * (rho - 1) + (rho - 1)**2 / rho + v * u**2 + de / nu * u * fh + eta * P * (D**2 + de * Mh * fh)))
# ---------- one-variable identities, u = g^2 - 1
ug, pp = g**2 - 1, (de * (g**2 - 1) + 2 * (g - 1)) / (1 + de)
H = (g + 1)**2 - g**2 / (1 + de)
Phi = (2 * g + 1) / (g + 1)**2
check('u - s psi = -(g-1)^2 H', ug - g**2 * pp + (g - 1)**2 * H)
check('-2(g-1) + u/s = -(g-1)^2 (2g+1)/s = -(u^2/s) Phi', abs(-2 * (g - 1) + ug / g**2 + (g - 1)**2 * (2 * g + 1) / g**2) + abs((g - 1)**2 * (2 * g + 1) - ug**2 * Phi))
check('psi = k u with k - 1 = -(g-1)/((g+1)(1+delta)), psi - u = -u^2/((1+delta)(g+1)^2)',
      abs(pp - ug * (1 - (g - 1) / ((g + 1) * (1 + de)))) + abs(pp - ug + ug**2 / ((1 + de) * (g + 1)**2)))
Lam, a, b, Yq, ps = sp.symbols('Lambda a b Yq psi')
quad = ps * (1 + Yq) - Lam * (Yq + a * u) * (Yq + b * u)
top = ps - ps * (a + b) * u / 2 + ps**2 / (4 * Lam) + Lam * (a - b)**2 * u**2 / 4
check('maximum over Y of psi Y - Lambda(Y-1+au)(Y-1+bu)', quad.subs(Yq, ps / (2 * Lam) - (a + b) * u / 2) - top)
check('    at psi_v = Lambda((a+b)u - 2) it is -Lambda(1-au)(1-bu)', top.subs(ps, Lam * ((a + b) * u - 2)) + Lam * (1 - a * u) * (1 - b * u))
check('    and there psi Y - Lambda(..)(..) = -Lambda(1-au)(1-bu) - Lambda Y^2',
      quad.subs(ps, Lam * ((a + b) * u - 2)) + Lam * (1 - a * u) * (1 - b * u) + Lam * (1 + Yq)**2)
P_, d, w = sp.symbols('P d w')
R0 = 1 + P_
LL = P_**2 / (R0 * (R0 - 1 - d))
aa, bb = 1 / P_, -d / P_
S_ = 1 - w
check('case I: Lambda = 1/((1+a)(1+b)), Lambda(1-au)(1-bu) = (1-s/R0)(1+ds/(P-d))',
      abs(LL - 1 / ((1 + aa) * (1 + bb))) + abs(LL * (1 + aa * w) * (1 + bb * w) - (1 - S_ / R0) * (1 + d * S_ / (P_ - d))))

# case I with beta = 1 (d = 0), s <= 1
sq = g**2
wq, etq = 1 - sq, 3 * sq - 1
cq = 1 - sq - sq * P_ * (2 * P_ + wq) / (R0 * P_)
Gq = cq * (P_ + wq) / P_ + 1 - sq / R0 - wq - (1 - g)**2
fq = (wq**2 - etq * P_) * (P_ + wq) + sq * P_**2 - (1 - g)**2 * P_ * R0
check('d = 0: c R0 = w^2 - (3s-1)P, G P R0 = f(P)', abs(cq * R0 - wq**2 + etq * P_) + abs(Gq * P_ * R0 - fq))
check('    f(0) = w^3, coefficient of P^2 is 2g - 3s', abs(fq.subs(P_, 0) - wq**3) + abs(sp.expand(fq).coeff(P_, 2) - 2 * g + 3 * sq))
Pz = wq**2 / etq
check('    f at P = w^2/(3s-1) = P^2 (1-g)^2 s [(1+g)^2 - 1 - s]/w^2', fq.subs(P_, Pz) - Pz**2 * (1 - g)**2 * sq * ((1 + g)**2 - 1 - sq) / wq**2)
check('    c + Lambda(1-au)(1-bu) - w - (1-g)^2 = 2g - 3s + s^2/R0', cq + 1 - sq / R0 - wq - (1 - g)**2 - 2 * g + 3 * sq - sq**2 / R0)
Kq = 4 * sq * Phi
check('    C2 at P = w^2/(3s-1): K P R0 - (P+w)^2 = 2 g^3 * 4 s^2 w^2/((g+1)^2 (3s-1)^2)',
      Kq * Pz * (1 + Pz) - (Pz + wq)**2 - 8 * g**3 * sq**2 * wq**2 / ((g + 1)**2 * etq**2))

# psi = 0, reduction to T.  X = 1 + T - G, y = G - 1, T = X + y
X, y, bq, ta, vq = sp.symbols('X y b tau vq')
K, Jq = X + (X - 1) * y + y**2, 4 * X * (1 + y) - 1
K2 = (1 - bq)**2 + (2 * y - 1) * (1 - bq) + K
F = lambda UU, V: UU**2 + (2 * y - 1) * UU * V + K * V**2
check('X tau Q = U^2 + (2y-1)U v^ + K v^2 for k = 1/X', X * ((U + (X + y - 1) * vq) * (U + y * vq) / X - vq * (U - vq)) - F(U, vq))
q0 = sp.symbols('q0')
quadv = F(-q0 + (1 - bq) * vq, vq)
mini = sp.solve(sp.diff(quadv, vq), vq)[0]
check('minimum over v^ of F(-q0+(1-b)v^, v^) = q0^2 J/(4 K2)', quadv.subs(vq, mini) - q0**2 * Jq / (4 * K2))
check('K = T + (T-2)y, K2 = K + (1-b)(2y-b)', abs(K - (X + y) - (X + y - 2) * y) + abs(K2 - K - (1 - bq) * (2 * y - bq)))
check('4XK = T J + T - 8Xy, J = 4T - 1 + 4y(X-1)', abs(4 * X * K - (X + y) * Jq - (X + y) + 8 * X * y) + abs(Jq - 4 * (X + y) + 1 - 4 * y * (X - 1)))
check('(b+tau)^2 - b(1+tau)^2 = (1-b)(tau^2-b)', (bq + ta)**2 - bq * (1 + ta)**2 - (1 - bq) * (ta**2 - bq))
rr = 1 / (1 - bq)
check('N = -u(rho-1) - (rho-1)^2/rho = b(t-b)/(1-b) for u = -t, rho = 1/(1-b)',
      sp.symbols('tt') * (rr - 1) - (rr - 1)**2 / rr - bq * (sp.symbols('tt') - bq) / (1 - bq))

# ---------- lifelong immunity, delta = 0, general units, births mu; q = second stage's share of infections
mu, bI, a0, g0, r0, x0, ast = sp.symbols('mu beta_I alpha g r0 x0 ast', positive=True)      # g = gamma + mu, r0 = alpha + kappa + mu
rA = (mu - r0 * ast) / x0                                                # nu + mu, from x' = 0 at x* = x0
yst = a0 * ast / g0
bA_ = (r0 - bI * x0 * a0 / g0) / x0                                      # a' = 0
xx, aa_, yy = x0 * s, ast * e, yst * v
Jx = xx * (bA_ * aa_ + bI * yy)
qq = bI * x0 * a0 / (g0 * r0)
dV = ((1 - 1 / s) * (mu - rA * xx - Jx) + (1 - 1 / e) * (Jx - r0 * aa_)
      + qq * r0 / a0 * (1 - 1 / v) * (a0 * aa_ - g0 * yy))
check("delta = 0: V' = -(nu+mu) x* u^2/s - J* [(1-q) u^2/s + q (1/s + s rho + 1/rho - 3)]",
      dV + rA * x0 * u**2 / s + r0 * ast * ((1 - qq) * u**2 / s + qq * (1 / s + s * rho + 1 / rho - 3)))

# control
check('CONTROL (must be WRONG): c1 = B N/(1+delta) - m b1', c1 - B * N / (1 + de) + m * b1)
bad -= 1
print('errors:', bad)
sys.exit(bad)

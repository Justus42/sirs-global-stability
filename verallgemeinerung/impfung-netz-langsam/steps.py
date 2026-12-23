"""Every single estimate of SATZ.md, sections 4 to 8a, on random parameters.  A value below -1e-9 (relative) counts as violated."""
import numpy as np
from city import city, h, h1

rng = np.random.default_rng(3)
n = 3_000_000


def unit():
    x, t, k = rng.random(n), np.exp(-rng.exponential(4, n)), rng.integers(0, 4, n)
    return np.clip(np.where(k == 0, t, np.where(k == 1, 1 - t, x)), 1e-9, 1 - 1e-9)


def wide(L):
    return np.exp(rng.uniform(-L, L, n))


def check(name, lhs, rhs, ok=True, expect=True):
    ok = np.broadcast_to(ok, (n,)) & np.isfinite(lhs) & np.isfinite(rhs)
    d = np.where(ok, (lhs - rhs) / (np.abs(lhs) + np.abs(rhs) + 1e-300), np.inf)
    # differences that are rounding of terms of size 1 are not counted
    bad = ((d < -1e-9) & (lhs - rhs < -1e-12)).sum()
    word = "ok" if (bad == 0) == expect else "FAILED"
    print(f"{name:78s} tested {ok.sum():8d} violated {bad:7d}  {word}")


# rates
de, P = wide(6), wide(6)
nu = np.exp(-rng.exponential(3, n)) * (rng.random(n) > .05)
A = nu + de
l, R = (1 + de) / (A * P), 1 + P
nn = nu * l
b = 1 + nn
c = b / (l * R)
k = (1 + P / (1 + de)) / R
g = (1 - nu) * k
K = c / de + 1 / R
pp = P / R

# Lemma 1
th, T, jr, gr = unit(), wide(5), wide(5), unit()
T = np.where(rng.random(n) < .5, T, -unit())
gr = th + wide(4) * rng.integers(0, 2, n)
w = th * T / (1 + th * T)
check("(2) h(j/e) - w(j/e-1) + (g/r) w T >= h(1+theta T)", h(jr) - w * (jr - 1) + gr * w * T, h1(th * T))
check("    control: g/r = theta/2", h(jr) - w * (jr - 1) + th / 2 * w * T, h1(th * T), expect=False)

# Lemma 2: loss through the composition, Q < 0
as_, ka, t, be = unit(), unit(), wide(6), wide(6)
N = wide(4)
th2 = as_ + (1 - as_) * unit()
f = N * (1 - (1 - ka) * as_ * t / (1 + as_ * t))
check("(3) beta f + h(1+theta t) >= ln(1 + beta N)", be * f + h1(th2 * t), np.log1p(be * N))
check("    control: theta = a*/2", be * f + h1(as_ / 2 * t), np.log1p(be * N), expect=False)

# Q < 0, c = 1
q = unit()
Z = 1 - q
s = unit()
check("c = 1, u <= 0: zeta/s - 1 + ln s >= ln zeta", Z / s - 1 + np.log(s), np.log(Z))

# Q < 0, nu <= 1, c = c*
q = unit() / b
Z = 1 - q
check("n q <= zeta", Z, nn * q)
check("K >= k >= g", K, k)
check("k >= 1/R", k, 1 / R)
eta = (1 - q) * unit()
s = Z - eta
E = ((q + eta) / s - c * q / Z) * (Z - (-nn) * eta) + np.log(s / Z * (1 - g * q + b * q * (K * q + eta / R)))
check("lemma 4, case -u >= q:  E >= 0", E, 0 * E)
X0 = g * q - b * K * q * q
check("    (1-c)q + ln(1 - (1-c)q + b K q^2) >= 0", g * q + np.log1p(-X0), 0 * X0)
w_ = q * unit()                                   # -u in [0, q]
e = q - w_
G = 1 - g * q + b * q * (K * q - e / R)
B = Z * (1 + g * q) + g * (1 - nn) * q * e + nn * e * e * (1 + c * q / Z)
check("lemma 4, case 0 <= -u <= q:  G B >= zeta", G * B, Z)
X = g * q * (1 - w_)
check("    G >= 1 - X + n g q w", G, 1 - X + nn * g * q * w_)
check("    B >= zeta + X + n e (e - g q)", B, Z + X + nn * e * (e - g * q))
check("    q - X >= g q w", q - X, g * q * w_)
check("    result: (1-X+ngqw)(zeta+X+ne(e-gq)) >= zeta", (1 - X + nn * g * q * w_) * (Z + X + nn * e * (e - g * q)), Z)
sel = w_ > (1 - g) * q
d = q - w_ * (1 / q - 1 + q) - (2 * q - w_) * g * (1 - w_)
check("    d <= q(1-w)", q * (1 - w_), d, sel)
check("    d <= w(2 - 1/q)", w_ * (2 - 1 / q), d, sel)
check("    control: K = 0", (1 - g * q - b * q * e / R) * B, Z, expect=False)
u = P * unit()
e = u + q
N = 1 - l * u + b * q / de
G = 1 - g * q + b * q * (K * q - e / R)
B = Z * (1 + g * q) + g * (1 - nn) * q * e + nn * e * e * (1 + c * q / Z)
check("lemma 4, case u > 0:  G B > zeta", G * B, Z, N >= 0)
check("    g q s + n u e >= g q + b q u/R", g * q * (1 + u) + nn * u * e, g * q + b * q * u / R)

# 0 < Q < 1
s = 1 + P * unit()
u = s - 1
psi = s * h1(-u / s)
check("s^2 h(1/s) >= u^2/2 for s >= 1", s * psi, u * u / 2)
K1 = 1 - s * (1 - nu) * de / (R * A)
check("0 <= K1", K1, 0 * K1)
check("K1 <= b P/R", b * pp, K1)
Q = unit()
check("nu <= 1, u > 0: quadratic part", (psi + nn * u * u) / s + de**2 * pp * Q * Q / 2, de * u * Q * K1 / s)
T, w_ = unit(), unit()
check("nu <= 1, u < 0: loss", w_**2 / 2 + T**2 / 2 + de**2 * pp * Q**2, de * pp * Q * T + w_ * T * Q / R)
nf, df = np.exp(rng.exponential(3, n)), unit()                  # nu >= 1, delta <= 1
lf = (1 + df) / ((nf + df) * P)
tf = 1 / (nf * lf * R)
check("nu >= 1: t <= 1", 1 + 0 * tf, tf)
lhs = (psi + nf * lf * u * u) / s + tf * df**2 * (1 + df) * Q * Q / 2
check("nu >= 1, u > 0: quadratic part", lhs, df * u * Q / s + tf * df**2 * (nf - 1) * lf * u * Q)
check("    control: a tenth of the slope", (psi + nf * lf * u * u) / s + tf * df**2 * (1 + df) * Q * Q / 20,
      df * u * Q / s + tf * df**2 * (nf - 1) * lf * u * Q / 10, expect=False)

# estimates that were missing in the first version (finding 2 of pruefungen/pr-153.md)
q = unit()
Z = 1 - q
u = wide(6)
lq = l * q * u
M1 = np.maximum(Z, 1 - lq) + (1 - np.maximum(Z, 1 - lq)) * unit()         # anything allowed by M1 >= zeta, M1 >= 1 - l q u
nuf = np.exp(rng.exponential(3, n))
M2 = Z + nuf * l * (u + q) ** 2 / Z
check("lemma 3, u > 0, nu >= 1: M1 M2 > zeta", M1 * M2, Z)
check("    control: nu = 1/50 instead of nu >= 1", M1 * (Z + l * (u + q) ** 2 / Z / 50), Z, expect=False)
ga1, tau, N = wide(5), unit(), wide(4)                                    # ga1 = gamma - 1
thq = unit()
La = de * ga1 / thq
rho = wide(5)
yv = N * unit()
check("(7) with factor Lambda: g (gamma-1) y tau <= (rho/delta) Lambda Q Theta N", rho / de * La * Q * thq * tau * N, rho * Q * ga1 * yv * tau)
T = unit()
check("h(1 - Theta) >= Theta^2/2", h1(-T), T * T / 2)
rf = tf * df**2 * (1 + df)
check("nu >= 1, u > 0: loss", T * T / 2 + rf * Q * Q / 2, tf * df * Q * T)
w_ = unit()
check("nu >= 1, u < 0: loss", T * T / 2 + rf * Q * Q + df * w_ * Q, tf * df * Q * T * (1 + lf * w_))
check("    control: without delta w Q, and 30 times the loss in w", T * T / 2 + rf * Q * Q, tf * df * Q * T * (1 + 30 * lf * w_), expect=False)

# section 8a: nu <= 1 under (e)
BB = b * pp
X8 = (2 - BB) * unit() ** .2                                              # X <= 2 - B
s = 1 + P * unit()
u = s - 1
psi = s * h1(-u / s)
K1 = 1 - s * (1 - nu) * de / (R * A)
check("8a, u > 0: mixed term", (psi + nn * u * u) / s + BB / 2 * de**2 * pp * Q * Q, de * u * Q * K1 / s)
check("8a, u > 0: loss", T * T / 2 + (1 - BB / 2) * de**2 * pp * Q * Q, de * np.sqrt(pp * X8) * Q * T)
check("    control: X = 3 (2 - B)", T * T / 2 + (1 - BB / 2) * de**2 * pp * Q * Q, de * np.sqrt(3 * pp * (2 - BB)) * Q * T, expect=False)
s = unit()
w_ = 1 - s
K1 = 1 - s * (1 - nu) * de / (R * A)
check("8a, u < 0: K1/s >= B", K1 / s, BB)
c2 = de * BB + np.sqrt((1 + 2 * nn) * (1 - X8 / 2))                       # largest value (e) allows
have = h1(w_ / s) + nn * w_**2 / s + de * w_ * Q * K1 / s + de**2 * pp * Q * Q + T * T / 2
check("8a, u < 0: loss", have, de * np.sqrt(pp * X8) * Q * T + c2 * w_ * T * Q)
check("    control: loss with w four times as large", have, de * np.sqrt(pp * X8) * Q * T + 4 * c2 * w_ * T * Q, expect=False)


def cond_e(La):
    X = La**2 * P / ((1 + de) ** 2 * R)
    return np.minimum(2 - BB - X, de * BB + np.sqrt((1 + 2 * nn) * np.maximum(1 - X / 2, 0)) - La * de / (A * R))


one = np.ones(n)
check("(d) implies (e)", 1 + cond_e(one * unit()), one)
LP = np.minimum((1 + de) * np.sqrt(R / P), P * A + nu * (1 + de))
check("the condition of the reviewer implies (e)", 1 + cond_e(LP * (1 - 1e-9)), one)
sel = de**2 * (1 + de) <= 4 * nu * A
check("(e') implies (e)", 1 + cond_e((1 + de) * (1 - 1e-9)), one, sel)
check("    control: (e') without its second part", 1 + cond_e((1 + de) * (1 - 1e-9)), one, expect=False)

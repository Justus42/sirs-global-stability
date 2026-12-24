"""Every estimate of the proof in SATZ.md on random and on critical parameters.  Usage: steps.py SEED

Notation as in SATZ.md: q = s^(-1/2), t = 1 - q, p = 1/(1+l), g = slope, be = -g for ze < 1.
Each line: name, tested, violated, smallest value relative to the natural size.
A rounding allowance of 4e-15 (1 + b + l) is added, so very large l and n are tested less sharply.
"""
import sys
import numpy as np
from storage import h, phi, slope

np.seterr(all="ignore")
M = 1500000
rng = np.random.default_rng(int(sys.argv[1]))
U = rng.uniform


def pick(*c):
    k = rng.integers(0, len(c), M)
    return np.choose(k, c)


def small():
    return np.exp(-U(0, 9, M))


def show(name, E, size, ok, control=False):
    ok = ok & np.isfinite(E) & (size > 0)
    tol = 4e-15 * (1 + b + l)                       # rounding of terms of size b and l
    r = np.where(ok, (E + tol) / size, np.inf)
    bad = (r < -1e-8).sum()
    flag = "" if (bad > 0) == control else "   <-- UNEXPECTED"
    print(f"{'control ' if control else ''}{name:46s} {ok.sum():8d} {bad:7d}  {r.min():10.2e}{flag}", flush=True)


l = np.exp(U(-7, 14, M))
nu = pick(np.ones(M), U(0, 1, M), np.exp(-U(0, 14, M)), np.exp(U(0, 7, M)))
n = nu * l
b, p = 1 + n, 1 / (1 + l)
m = pick(np.exp(U(-8, 5, M)), np.exp(U(-1.5, 1.5, M)), b * np.exp(U(-6, 4, M)))
xi = m / b
rho = pick(U(0, 1, M), small(), 1 - small(), np.minimum(np.exp(U(-1.5, 2, M)) / b, .9999))
w = pick(U(0, 1, M), small(), rho * U(0, 1, M), rho * (1 - small()), np.minimum(xi * np.exp(U(-1, 1, M)), .999), np.minimum(rho * (1 + small()), .9999))
u = pick(np.exp(U(-9, 5, M)), np.exp(U(-3, 3, M)) / l, xi * np.exp(U(-1, 1, M)), rho * np.exp(U(-1, 1, M)), U(0, 1, M) / l)
mu = pick(U(0, 1, M), small(), 1 - small(), np.minimum(np.exp(U(-3, 3, M)) / l, 1), np.exp(-U(0, 14, M)))
slow, fast = n < l, n >= l
zu, zd = 1 + xi, 1 - rho
gu, be = slope(zu, l, n), -slope(zd, l, n)
G = xi / (1 + xi)
show("0 < g <= 1 - 1/ze", G - gu, G, gu > 0)
show("0 < be <= 1/ze - 1", rho / zd - be, rho / zd, be > 0)


# --- 6: the city without natural deaths, E0(s, ze), N = max(1 - l u, 0)
def E0(uu, x, g, cost):
    s = 1 + uu
    N = np.maximum(1 - l * uu, 0)
    Y = b * x - n * uu
    return h(1 / s) - uu / s * Y + g * (1 + Y - N) - cost(abs(g) * N)


half = lambda X: X * X / 2
okp = l * u <= 1
S = lambda uu, x: np.minimum(1, uu**2 / (1 + uu)**2 + x**2)
for nm, uu, ok in (("s<1", -w, w > 0), ("s>1", u, okp)):
    show(f"7 E0, ze>1, nu<1, {nm}, cost X^2/2", E0(uu, xi, gu, half), S(uu, xi), slow & ok)
    show(f"7 E0, ze>1, nu>=1, {nm}, cost phi", E0(uu, xi, gu, phi), S(uu, xi), fast & ok)
    show(f"7 E0, ze>1, nu>=1, {nm}, l<=1 or s>1, X^2/2", E0(uu, xi, gu, half), S(uu, xi), fast & ok & ((l <= 1) | (uu > 0)))
for nm, uu in (("s<1", -w), ("s>1", u)):
    show(f"7 E0, ze<1, {nm}", E0(uu, -rho, -be, phi), S(uu, rho), be > 0)


# --- 7: delta = 0, any mu in (0,1]; full expression after minimising over the scale A
def corner(uu, x, g, muu, cost, N):
    s = 1 + uu
    q = 1 / np.sqrt(s)
    MM = b + muu * l * (1 + s)
    GG = g * (b - muu) * (1 + x)
    root = 2 * q * GG / (np.sqrt(np.maximum(1 + GG / MM, 0)) + 1)      # 2 q (sqrt(M(M+G)) - M)
    return (2 * h(q) + n * (1 / q**2 - 3 + 2 * q) + 2 * muu * l * (1 - q)**2 / q + root
            - g * (b - muu) - g * n * uu + (1 - muu) * g * (1 - N) - cost)


D0 = (b - mu) / mu * (xi - zu * gu)
for nm, uu, ok in (("s<1", -w, w > 0), ("s>1", u, okp)):
    N = 1 - l * uu - D0
    X = gu * np.maximum(N, 0)
    show(f"8a corner, ze>1, nu<1, {nm}", corner(uu, xi, gu, mu, (1 - mu) * X * X / 2, N), S(uu, gu), slow & ok & (N >= 0))
    N = 1 - l * uu
    X = gu * N
    show(f"8a corner, ze>1, nu>=1, {nm}, X^2/2", corner(uu, xi, gu, mu, (1 - mu) * X * X / 2, N), S(uu, gu), fast & ok & ((l <= 1) | (uu > 0)))
    show(f"8a corner, ze>1, nu>=1, {nm}, tangent", corner(uu, xi, gu, mu, phi(X) - mu * X * X / 2 / (1 + X), N), S(uu, gu), fast & ok & (l >= 1) & (uu < 0) if nm == "s<1" else fast & False)
D1 = (b - mu) / mu * (rho - zd * be)
for nm, uu in (("s<1", -w), ("s>1", u)):
    N = np.maximum(1 - l * uu + np.maximum(D1, 0), 0)
    show(f"8a corner, ze<1, {nm}", corner(uu, -rho, -be, mu, (1 - mu) * phi(be * N), N), S(uu, np.minimum(be * zd, 1)), be > 0)

# --- 8: mu = 1 with z* = 0
T0 = lambda uu, x, g: 2 * h((1 + uu)**-.5) + 2 * l * (1 - (1 + uu)**-.5)**2 * (1 + uu)**.5 + n * (x - uu) * (g - uu / (1 + uu))
show("8b T0, ze>1, s>1", T0(u, xi, gu), S(u, 0) * (1 + l) + n * xi * gu, okp)
show("8b T0, ze>1, s<1", T0(-w, xi, gu), S(w, 0), w > 0)
show("8b T0, ze<1, s>1", T0(u, -rho, -be), S(u, 0), be > 0)
show("8b T0, ze<1, s<1", T0(-w, -rho, -be), S(w, 0) * (1 + l), (be > 0) & (w > 0))
X = gu * (1 + l * w)
show("8b T0 with tangent rest, nu>=1, s<1", T0(-w, xi, gu) - phi(X) + X * X / 2 / (1 + X), S(w, gu), fast & (l >= 1) & (w > 0))

# --- single estimates
q = pick(U(0, 1, M), 1 - small(), np.exp(U(0, 5, M)), 1 + small(), np.exp(-U(0, 5, M)))
gg = U(0, 1, M)
t = 1 - q
show("(1-g)/q^2 + 2q/sqrt(1-g) >= 3", (1 - gg) / q**2 + 2 * q / np.sqrt(1 - gg) - 3, 1 + 1 / q**2, q > 0)
q1 = (1 - w)**-.5
show("2(1-q)^2/q >= w^2/2", 2 * (1 - q1)**2 / q1 - w * w / 2, w * w, w > 1e-6)
k = l * mu / (1 - mu)
th = m / (1 + m)
g1 = th * p
P = lambda g: 2 * g * zu / (np.sqrt(1 + g * zu) + 1) - g
show("theta: b P >= g theta/2", b * P(g1) - g1 * th / 2, g1 * th, slow)
show("theta: b(xi - ze g) = g l (1 - nu + m)", -abs(b * (xi - zu * g1) - g1 * l * (1 - nu + m)) + 1e-9 * b * xi * (1 + l), b * xi * (1 + l), slow)
f2 = 1 - 1 / (2 * m)
g2 = f2 * p
o2 = slow & (m >= 1) & (l >= .5)
show("2nd: g <= 1 - 1/ze", G - g2, G, o2)
show("2nd: b P >= 0.41 g", b * P(g2) - .41 * g2, g2, o2)
show("2nd: J >= 1 - nu + 0.732", b * (xi - zu * g2) - g2 * l * (1 - nu + .732), b * xi, o2)
cc = U(0, 1, M)
show("sqrt(2(c + 0.732)) - c >= 0.86", np.sqrt(2 * (cc + .732)) - cc - .86, np.ones(M), cc >= 0)
V = U(0, 1, M)
mm = np.exp(U(-6, 6, M))
f = np.where(mm > 1, 1 - 1 / (2 * mm), mm / (1 + mm))
show("8b m(V - f) <= V^2/2", V * V / 2 - mm * (V - f), V * V, V > 0)
show("8b m(V - theta) <= V^2", V * V - mm * (V - mm / (1 + mm)), V * V, V > 0)
# section 7e, second branch
a = pick(U(0, 1, M), small(), 1 - small())
sg = pick(U(0, 1, M), 1 - small(), small())
nn = np.exp(U(-9, 12, M))
s2 = (1 - a) * sg
I = 1 - a + a * (1 + 1 / nn) * (1 + (nn + (1 - a) / a) * (1 - s2))
show("7 second branch, sigma<1", nn * (1 - sg)**2 / sg - a * (1 - sg) + np.log(sg * I), np.minimum(1, (1 - sg)**2 + a * a), sg < 1)
# section 8a, ze<1, s>1, N<1: the abstract inequality
q = np.minimum(q, 1 / q)
t = 1 - q
uq = 1 / q**2 - 1
show("polynomial (3q-1-q^2)(1+q)^2 <= 6q^3", 6 * q**3 - (3 * q - 1 - q * q) * (1 + q)**2, np.ones(M), q < 1)
de = pick(U(0, 2, M), 2 * small(), 2 - 2 * small())
aa = de - de * de / 4
lam = pick(1 / aa - 1, (1 / aa - 1) * U(0, 1, M), np.minimum(np.exp(U(-2, .2, M)) / uq, 1 / aa - 1))
XX = (1 - mu) * de
Nl = 1 - lam * uq + (1 - mu) / mu * aa * lam
val = 2 * h(q) + 2 * mu * lam * t * t / q + XX * (Nl - q)
show("8a T >= 0", val, np.minimum(1, t * t) + mu * lam * t * t / q, (Nl >= 0) & (t > 1e-7))
pts = np.array([np.exp(-1), .375, .39, .42, .5, .6, .7, .77])
Aq = (1 - pts) * ((1 + pts) / (3 * pts**2) - 1)
print("table for de >= 1:", (((4 * Aq[:-1] + 2.25)**2 / 100) <= 2 * h(pts[1:])).all(), "last A <= 0:", Aq[-1] <= 0)
# reserve
r = 1 + np.exp(U(-7, 7, M))
ka = pick(U(0, 1, M), small(), 1 - small())
ga = (r - ka) / (r - 1)
Th = ga / r * U(0, 1, M)
show("4 (1-ka)/(ga-Th) <= sqrt(1-ka) for Th <= 1", np.sqrt(1 - ka) - (1 - ka) / (ga - Th), np.sqrt(1 - ka), Th <= 1)
show("4 (1-ka)/(ga-Th) <= 1", 1 - (1 - ka) / (ga - Th), np.ones(M), Th > 0)

# --- controls: must be violated
show("8b T0 with theta for all m", T0(u, xi, th * p), S(u, 0) * (1 + l) + n * xi * th * p, slow & okp, control=True)
N = np.maximum(1 - l * u, 0)
b1 = rho / zd
show("8a corner with be = 1/ze - 1 for nu<1", corner(u, -rho, -b1, mu, (1 - mu) * phi(b1 * N), N), S(u, np.minimum(rho, 1)), slow & (b * rho > 1), control=True)
show("7 E0 with g/2", E0(u, xi, gu / 2, half), S(u, xi), slow & okp, control=True)
be0 = b * rho / zd * p
show("7 E0 with first branch only", E0(-w, -rho, -be0, phi), S(w, rho), slow & (w > 0), control=True)

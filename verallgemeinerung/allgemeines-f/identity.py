"""Exact (sympy): the linear identities of the proof."""
import sympy as sp
a, r, d, dl, s, xi, y0, V, Z, J0 = sp.symbols("a r d delta rho xi ys v1 zeta Js", positive=True)
g = (r - s) * (d - s) / dl            # definition of rho
lam, K = dl / (d - s), (d - s) / (r + d - s)
J0 = r * y0
ze = Z                                 # z - z*
yd = y0 * V                            # y - y*,  V = v - 1
I = -a * xi + dl * ze                  # inflow minus its equilibrium value J*
m = xi + yd + lam * ze
dm = -a * xi + dl * ze - r * yd + lam * (g * yd - d * ze)
print("m' = -rho m + (rho - a) xi        :", sp.simplify(dm + s * m - (s - a) * xi) == 0)
b = a * r * d / (s * (r + d - s))
xi1 = s * m / (s - a)
mu = K * r * (s - a) / s**2
line = I - K * (I - J0 * V) + mu * s * (xi - xi1) + b * xi
print("bracket = -b xi                   :", sp.simplify(line) == 0)
line0 = (I - K * (I - J0 * V)).subs(s, a) + r * d / (r + d - a) * xi
print("case rho = a, m = 0               :", sp.simplify(line0.subs(ze, sp.solve(m.subs(s, a), ze)[0])) == 0)
one_minus_x = J0 * (1 - g * dl / (r * d)) / a
print("b (1 - x*) = r y*                 :", sp.simplify(b * one_minus_x - r * y0) == 0)
print("K(1-x*)/y* = rho(d-rho)/(a d)     :", sp.simplify(K * one_minus_x / y0 - s * (d - s) / (a * d)) == 0)
print("control, K halved                 :", sp.simplify(line.subs(K, K / 2)) == 0)

# Formula (3) for one city, 50 digits: V' from the vector field against the right-hand side.  f(x) = x^e, e random.
import random
import mpmath as mp
mp.mp.dps = 50
random.seed(1)
h = lambda q: q - 1 - mp.log(q)
worst = worst_wrong = mp.mpf(0)
for k in range(2000):
    A, G_, D_, p, q = [mp.mpf(10) ** random.uniform(-2, 2) for _ in range(5)]
    if k % 4 == 0:
        p = q = mp.mpf(0)                       # equal death rates, total 1
    if k % 4 == 1:
        D_ = mp.mpf(0)                          # no loss of immunity
    R, Dd, e = A + p + G_, A + q + D_, mp.mpf(random.uniform(.1, 5))
    S = A if k % 4 == 0 else ((R + Dd) - mp.sqrt((R - Dd) ** 2 + 4 * G_ * D_)) / 2
    xs = mp.mpf(random.uniform(.05, .95))
    J = A * (1 - xs) / (1 - G_ * D_ / (R * Dd))
    ys, zs = J / R, G_ * J / (R * Dd)
    x, u, t = [mp.mpf(random.uniform(.01, .99)) for _ in range(3)]
    tot = 1 if k % 4 == 0 else x + (1 - x) * t
    y, phi = (tot - x) * u, mp.mpf(10) ** random.uniform(-1, 1)
    z = tot - x - y
    w, v = (xs / x) ** e, y / ys
    th, Jn = 1 - w, J * phi / w
    dx, dy, dz = A * (1 - x) + D_ * z - Jn, Jn - R * y, G_ * y - Dd * z
    if k % 4 == 1:
        Kk, bb, kap = mp.mpf(0), A, mp.mpf(0)
    else:
        Kk, bb = (Dd - S) / (R + Dd - S), A * R * Dd / (S * (R + Dd - S))
        kap = Kk * R * (S - A) / S ** 2
    eta, deta, the = x, mp.mpf(0), th
    if kap:
        la = D_ / (Dd - S)
        eta = xs + S / (S - A) * (x - xs + y - ys + la * (z - zs))
        deta = S / (S - A) * (dx + dy + la * dz)
        the = 1 - (xs / eta) ** e if eta > 0 else th    # any value works in the identity
    left = (1 - Kk) * th * dx + (1 - 1 / v) * dy + kap * the * deta
    pi = 1 - Kk * v * th
    if pi <= 0:
        continue
    right = J * (h(phi) - h(v)) - J * h(phi * pi / (v * w)) - J * (h(w) - h(pi)) - bb * th * (x - xs) \
        - kap * S * (th - the) * (x - eta)
    scale = abs(left) + abs(right) + J * (h(phi) + h(v))
    worst = max(worst, abs(left - right) / scale)
    worst_wrong = max(worst_wrong, abs(left - right - J * th * Kk / 10) / scale)
print("formula (3), largest relative error:", mp.nstr(worst, 3), "  control:", mp.nstr(worst_wrong, 3))

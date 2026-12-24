"""Exact checks for pull request 236, written from the text of SATZ.md only (no code of the author imported)."""
import random
from fractions import Fraction as Q

import sympy as sp

# --- sections 2 and 3: free symbols are the rates and Y; everything else follows from the equilibrium equations
g, m, d1, d2, Y, s, v, a1, a2, ph = sp.symbols("gamma mu delta1 delta2 Y s v u1 u phi", positive=True)
r = g + m
Z1 = g * Y / (d1 + m)
Z2 = d1 * Z1 / (d2 + m)
M, N = Z1 + Z2, Y + Z1 + Z2
X = 1 - N
zero = lambda e: sp.simplify(sp.together(e)) == 0

flow = r * Y * s * ph                                  # x f, because X f* = r Y
xd = m * (1 - X * s) + d2 * Z2 * a2 - flow
yd = flow - r * Y * v
z1d = g * Y * v - (d1 + m) * Z1 * a1
z2d = d1 * Z1 * a1 - (d2 + m) * Z2 * a2
one = {s: 1, v: 1, a1: 1, a2: 1, ph: 1}
print("equilibrium:", all(zero(e.subs(one)) for e in (xd, yd, z1d, z2d)))


def U_dot(wx, w1, w2):
    return (wx * (1 - 1 / s) * xd + (1 - 1 / v) * yd + w1 * (1 - 1 / a1) * z1d + w2 * (1 - 1 / a2) * z2d) / (r * Y)


k, lam, th = m * M / (g * Y), M / N, Y / N
wx, w1, w2 = r * M / (g * N), r * d2 * Z1 * Z2 / (g**2 * M), r * d2 * Z2 / (g * d1)
R0 = -lam * (1 - 1 / s) * a2 + Z1 * (1 - 1 / a2) * (a2 - a1) + Y * Z1 / M * (1 - 1 / a1) * (a1 - v)
R1 = -(1 - 1 / s) * (1 - X * s) / N
c = (1 - k) * (s + th * v * (1 - s)) + k * s
# U' = (phi - ln phi) - (v - ln v) + 1 + ln(phi/v) - (phi/v) c - R : the logarithms cancel
print("(1) and 1-k = delta2 Z2/(gamma Y):", zero(1 - k - d2 * Z2 / (g * Y)))
print("step 1:", zero(U_dot(wx, w1, w2) - (ph - v + 1 - ph / v * c - (1 - k) * R0 - k * R1)))
print("control, weight at x without births:", not zero(U_dot(lam, w1, w2) - (ph - v + 1 - ph / v * c - (1 - k) * R0 - k * R1)))
Xs, ls = sp.symbols("X logs")
print("step 3, N F1 = X h(s) + h(1/s):",
      zero((1 - Xs) * ls - (1 - 1 / s) * (1 - Xs * s) - Xs * (s - 1 - ls) - (1 / s - 1 + ls)))

# --- section 6
A, S, w = sp.symbols("a S omega", positive=True)
q = (A - sp.I * w) / (A**2 + w**2)
re = sp.expand(sp.re(sp.expand((q + q**2 + q**3) * (A**2 + w**2) ** 3)))
P = (A - 1) * S**2 + (2 * A**2 - 3 * A) * S + 4 * A**3
print("numerator of Re P:", zero(re - sp.expand(P.subs(S, A**2 + w**2))))
print("discriminant:", zero(sp.discriminant(P, S) - A**2 * (-12 * A**2 + 4 * A + 9)))
root = [t for t in sp.solve(-12 * A**2 + 4 * A + 9, A)][0]
print("positive root - 1 = (2 sqrt 7 - 5)/6:", zero(root - 1 - (2 * sp.sqrt(7) - 5) / 6), float(root - 1),
      "| limit for 3/delta at mu = 1/80:", float(3 * 80 * (root - 1)))

L = sp.Symbol("L")


def poly(beta, gam, mu, ds):
    """Characteristic polynomial of (y, z1..zm), x eliminated, in exact fractions."""
    n = len(ds) + 1
    ratio, T = Q(1), Q(1)
    for i, dd in enumerate(ds):
        ratio *= (gam if i == 0 else ds[i - 1]) / (dd + mu)
        T += ratio
    F = beta * (1 - (gam + mu) / beta) / T
    J = sp.zeros(n, n)
    R = lambda t: sp.Rational(t.numerator, t.denominator)
    for j in range(n):
        J[0, j] = -R(F)
    for i, dd in enumerate(ds):
        J[i + 1, i] = R(gam if i == 0 else ds[i - 1])
        J[i + 1, i + 1] = -R(dd + mu)
    return sp.Poly(J.charpoly(L).as_expr().subs(sp.Symbol("lambda"), L), L)


def unstable(p):
    """Leading principal Hurwitz minors of a real quartic: 0 if all roots have Re < 0, else the number of roots with
    positive real part, counted with the sign changes of 1, D1, D2/D1, D3/D2, D4/D3."""
    e = p.all_coeffs()
    n = len(e) - 1
    H = sp.Matrix(n, n, lambda i, j: e[2 * j - i + 1] if 0 <= 2 * j - i + 1 <= n else 0)
    D = [sp.Integer(1)] + [H[:i, :i].det() for i in range(1, n + 1)]
    assert all(x != 0 for x in D)
    seq = [e[0]] + [D[i] / D[i - 1] for i in range(1, n + 1)]
    return sum(1 for x, y in zip(seq, seq[1:]) if x * y < 0)


one3 = (Q(1),) * 3
for mu in (Q(0), Q(1, 1000), Q(1, 100)):
    p = poly(Q(152), Q(133), mu, one3)
    print(f"beta 152, gamma 133, delta 1 1 1, mu {mu}: right half plane {unstable(p)}, numerically "
          f"{sum(1 for t in p.nroots(n=30, maxsteps=500) if sp.re(t) > 0)}")

# sharpness: for mu/delta below the border the proof gives beta y* and gamma; above it nothing may be unstable
rng = random.Random(236)
for mu in (Q(1, 100), Q(3, 100), Q(47, 1000), Q(484, 10000)):
    a = 1 + mu
    Sv = a * (3 - 2 * a) / (2 * (a - 1))
    W2 = Sv - a * a
    assert W2 > 0
    val = ((a - 1) * Sv**2 + (2 * a * a - 3 * a) * Sv + 4 * a**3) / Sv**3          # Re P at the vertex, negative
    assert val < 0
    gam = Q(3, 2) / -val
    # -Im P = omega (S^2 + 2 a S + 4 a^2 - S) / S^3, F = omega / (gamma |Im P|)
    F = Sv**3 / (gam * (Sv**2 + 2 * a * Sv + 4 * a * a - Sv))
    T = 1 + gam * (1 / a + 1 / a**2 + 1 / a**3)
    b = gam + mu + F * T
    print(f"mu {mu}: gamma {float(gam):.4g}, beta {float(b):.6g}: right half plane {unstable(poly(b, gam, mu, one3))}")
bad = tested = 0
for mu in (Q(486, 10000), Q(1, 20), Q(1, 10), Q(1)):
    a = 1 + mu
    Sv = max(a * abs(3 - 2 * a) / (2 * (a - 1)), a * a)
    F0 = Sv**3 / (Sv**2 + 2 * a * Sv + 4 * a * a - Sv)
    for _ in range(150):
        gam = Q(round(1000 * 10 ** rng.uniform(0, 9)), 1000)
        F = F0 / gam * Q(round(10**6 * 10 ** rng.uniform(-2, 2)), 10**6)
        T = 1 + gam * (1 / a + 1 / a**2 + 1 / a**3)
        tested += 1
        bad += unstable(poly(gam + mu + F * T, gam, mu, one3)) > 0
print(f"mu/delta above the border: unstable {bad} of {tested} exact examples")

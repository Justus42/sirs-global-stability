"""Exakte Nachrechnung (Brüche, sympy) der Beispiele und Folgerungen aus PR 126. Eigenes Programm."""
from fractions import Fraction as Q
import random
import sympy as sp

# --- Beispiel `pair`
W = [[3, 6], [3, 1]]; mS = [Q(1), Q(3)]; mI = [Q(1, 2), Q(1)]; mR = mI; g = d = 1; nu = 0
x, y, z = [Q(1, 6), Q(1, 2)], [Q(1), Q(1)], [Q(2, 3), Q(1, 2)]
for i in range(2):
    F = sum(W[i][j] * y[j] for j in range(2)); J = x[i] * F
    assert mS[i] * (1 - x[i]) - nu * x[i] + d * z[i] - J == 0
    assert J - (g + mI[i]) * y[i] == 0 and g * y[i] + nu * x[i] - (d + mR[i]) * z[i] == 0
    a, r, e = mS[i] + nu, g + mI[i], d + mR[i]
    tau = 1; assert g * tau**2 - (r - e) * tau - d == 0
    q1 = r - g * tau
    eps = min(a, r * (a * e - d * nu) / (r * e - g * d),
              (e * (a * e - d * nu) + a * r**2 + g * d * (r + a + e)) / (r**2 + e**2 + 2 * g * d))
    p = mS[i] / (a * x[i])
    B = (F < eps * (1 + p) and F < 2 * (eps - a + a * p)) if p >= 1 else F < 2 * eps * p
    print(f"Stadt {i}: F*={F}, eps={eps}, p={p}, eps(1+p)={eps*(1+p)}, 2(eps-a+ap)={2*(eps-a+a*p)}; "
          f"(a-tau nu)/q1={(a-tau*nu)/q1}; (K) {a-tau*nu<=q1}, (Z) {a-tau*nu<=2*q1}, (B) {B}")
M = sp.Matrix(2, 2, lambda i, j: sp.Rational(W[i][j]) / (1 + sp.Rational(mI[j].numerator, mI[j].denominator)))
print("R0 =", max(M.eigenvals()), "=", sp.N(max(M.eigenvals()), 6))

# --- einfache Fassung => (Z), (K) => (Z): gamma, tau, delta rational, daraus mI - mR
random.seed(126); n = nz = nk = tight = 0; far = 0; without = 0
def rq(): return Q(random.randint(1, 60), random.randint(1, 60))
while n < 200000:
    g, d, t = rq(), rq(), rq(); D = g * t - d / t - g + d          # mI - mR
    mR = rq(); mI = mR + D
    if mI <= 0: continue
    v = random.choice([Q(0), 2 * g, rq(), 5 * rq()]); m = 2 * min(mI, mR) * random.choice([Q(1), Q(random.randint(1, 100), 100)])
    n += 1
    q1 = g + mI - g * t
    assert g * t**2 - ((g + mI) - (d + mR)) * t - d == 0 and q1 > 0
    Z = m + v - t * v <= 2 * q1; K = m + v - t * v <= q1
    assert Z or not K
    if v <= 2 * g or mR <= mI:
        assert Z; nz += 1; tight += m + v - t * v == 2 * q1
    elif not Z: without += 1
    nk += K
    # die Ordnung des alten Satzes gibt (K)
    s = m / 2
    if v <= g or mR <= mI: assert s + v - t * v <= q1; far += 1
print(f"{n} rationale Städte: einfache Fassung {nz}-mal erfüllt, (Z) galt immer, davon {tight}-mal mit Gleichheit; "
      f"(K) {nk}-mal, immer auch (Z); alte Ordnung {far}-mal, immer (K); "
      f"ohne Zusatzbedingung nu<=2 gamma oder mR<=mI verletzt mS<=2min(mI,mR) (Z) {without}-mal")

# --- Zustand ohne Infektion und (B) ohne Impfung, symbolisch
a, b, c, D, N, G = sp.symbols("mS mI mR delta nu gamma", positive=True)
x0 = a * (D + c) / (a * (D + c) + N * c); z0 = N * x0 / (D + c)
assert sp.simplify(a * (1 - x0) - N * x0 + D * z0) == 0
r, e = G + b, D + c
assert sp.simplify(r * a * e / (r * e - G * D) - a - a * G * D / (r * e - G * D)) == 0
assert sp.expand(e * a * e + a * r**2 + G * D * (r + a + e) - a * (r**2 + e**2 + 2 * G * D) - G * D * (r + e - a)) == 0
print("x0, z0 sind stationär; bei nu = 0 und mS <= r+e ist eps = mS")

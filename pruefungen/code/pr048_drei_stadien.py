"""Prüfung von Pull Request 48: Gegenbeispiel mit drei Stadien, unabhängig von Lean, exakt gerechnet.

Jacobi-Matrix im Gleichgewicht in rationalen Zahlen, Routh-Hurwitz exakt, dazu die Behauptung aus
ThreeStages.lean (quadratische Form Q mit Q' >= Q/100 im linearen Teil) exakt mit Sylvester. Danach
eine Simulation als Anschauung (kein Beleg). Aufruf: python3 pr048_drei_stadien.py
"""
import sympy as sp

b, r1, r2, r3, d = 321, 300, 1, 1, 1
I1, I2, I3, z = v = sp.symbols("I1 I2 I3 z")
x = 1 - I1 - I2 - I3 - z
F = sp.Matrix([b * x * I1 - r1 * I1, r1 * I1 - r2 * I2, r2 * I2 - r3 * I3, r3 * I3 - d * z])
sol = [s for s in sp.solve(list(F), v, dict=True) if s[I1] != 0]
assert len(sol) == 1
e = sol[0]
print("Gleichgewicht:", [e[k] for k in v], " x* =", x.subs(e))
assert [e[k] for k in v] == [sp.Rational(k, 96407) for k in (7, 2100, 2100, 2100)]
M = F.jacobian(v).subs(e)
l = sp.symbols("l")
p = sp.Poly(M.charpoly(l).as_expr(), l)
a = p.all_coeffs()
print("charakteristisches Polynom:", a)
# Grad 4: stabil genau dann, wenn alle a_i > 0 und a1 a2 a3 - a3^2 - a1^2 a4 > 0
H = a[1] * a[2] * a[3] - a[3] ** 2 - a[1] ** 2 * a[4]
print("Koeffizienten positiv:", all(c > 0 for c in a), " Hurwitz-Zahl:", H, "=", float(H))
assert H < 0                                    # also genau zwei Nullstellen mit positivem Realteil
print("Eigenwerte:", [sp.N(r, 8) for r in p.nroots(n=20)])

# Q aus ThreeStages.lean in den Koordinaten (300 I1, I2, I3, z)
Q = sp.Matrix([[22, 1, -5, -19], [1, 160, 168, 135], [-5, 168, 176, 146], [-19, 135, 146, 128]])
T = sp.diag(300, 1, 1, 1)
N = T * M * T.inv()
R = Q * N + N.T * Q - Q / 100
print("Hauptminoren von (Q' - Q/100):", [float(R[:k, :k].det()) for k in range(1, 5)])
assert all(R[:k, :k].det() > 0 for k in range(1, 5))
print("Q hat positive Richtung (I2):", Q[1, 1] > 0, " Eigenwerte von Q:", [round(float(t), 3) for t in
      sp.Matrix(Q).applyfunc(sp.Float).eigenvals()])

import numpy as np
from scipy.integrate import solve_ivp
f = sp.lambdify([v], list(F))
y0 = np.array([float(e[k]) for k in v]); es = y0.copy(); y0[1] += 1e-6
s = solve_ivp(lambda t, y: f(y), (0, 1500), y0, method="LSODA", rtol=1e-11, atol=1e-15, dense_output=True)
for t in (0, 100, 200, 300, 500, 1000, 1500):
    print("t =", t, " groesste Abweichung vom Gleichgewicht: %.3e" % np.abs(s.sol(t) - es).max())

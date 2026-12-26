"""History-based model: symbolic check of the identity behind Theorem 2, with births = deaths = m.

W = ln(Y2)/b2 - alpha ln(Y1)/b1 + a12/(g1+m+w1) * T,   T = R1 + J2 + P,   alpha = 1 - a12 g1/(g1+m+w1)
claim: W' = (inv2 - 1)/R02 - (sum of non-negative terms), inv2 = invasion number of strain 2 into E1.
"""
import sympy as sp

S, I1, I2, J1, J2, R1, R2 = sp.symbols("S I1 I2 J1 J2 R1 R2", nonnegative=True)
b1, b2, g1, g2, w1, w2, w3, a12, a21 = sp.symbols("b1 b2 g1 g2 w1 w2 w3 a12 a21", positive=True)
m = sp.symbols("m", nonnegative=True)
Y1, Y2 = I1 + J1, I2 + J2
P = 1 - S - Y1 - Y2 - R1 - R2
R01, R02 = b1 / (g1 + m), b2 / (g2 + m)
r1 = (1 - 1 / R01) * g1 / (g1 + m + w1)  # share of R1 in the equilibrium E1
inv2 = R02 * (1 / R01 + a12 * r1)

# E1 is an equilibrium of the model without strain 2
i1 = (m + w1) * r1 / g1
print("E1 check:", sp.simplify(m * (1 - 1 / R01) - b1 * i1 / R01 + w1 * r1), sp.simplify(1 / R01 + i1 + r1 - 1))

for closure in ("single", "reset"):
    dJ2 = b2 * a12 * R1 * Y2 - (g2 + m) * J2
    if closure == "single":
        dR1 = g1 * I1 - b2 * a12 * R1 * Y2 - (w1 + m) * R1 + w2 * P
        dP = g1 * J1 + g2 * J2 - (w1 + w2 + m) * P
        loss = w1
    else:
        dR1 = g1 * I1 - b2 * a12 * R1 * Y2 - (w1 + m) * R1
        dP = g1 * J1 + g2 * J2 - (w3 + m) * P
        loss = w3
    k = a12 / (g1 + m + w1)
    alpha = 1 - k * g1
    dW = (b2 * (S + a12 * R1) - (g2 + m)) / b2 - alpha * (b1 * (S + a21 * R2) - (g1 + m)) / b1 + k * (dR1 + dJ2 + dP)
    good = alpha * a21 * R2 + k * (g1 * (I2 + R2) + (g1 + m) * J2 + (g1 + m + loss) * P)
    print(closure, "W' - claim =", sp.simplify(dW - ((inv2 - 1) / R02 - good)))

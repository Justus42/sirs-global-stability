"""R0, equilibrium, conditions (K), (Z), (B); everything from the original equations, 60 digits."""
from mpmath import mp, mpf, sqrt, nstr
import model
R0sq, eq = model.equilibrium()
print("R0 =", nstr(sqrt(R0sq), 20))
prev = {"M": "C", "C": "M"}
for k, c in (("M", model.M), ("C", model.C)):
    q = eq[k]; lam = c["W"] * eq[prev[k]]["y"]
    res = [c["muS"] * (1 - q["x"]) - q["x"] * lam + c["delta"] * q["z"],
           q["x"] * lam - (c["gamma"] + c["muI"]) * q["y"],
           c["gamma"] * q["y"] - (c["delta"] + c["muR"]) * q["z"]]
    print(k, "x*,y*,z* =", *(nstr(q[s], 16) for s in "xyz"), "| A F B r e =", *(nstr(q[s], 15) for s in "AFBre"))
    print("  residual of the original equations:", *(nstr(abs(s), 3) for s in res))
    a, r, e, g, d = c["muS"], q["r"], q["e"], c["gamma"], c["delta"]
    L = model.derived(c)[2]
    q1 = 2 * L / ((r + e) + sqrt((r + e) ** 2 - 4 * L))       # smaller root of s^2-(r+e)s+L
    tau = (r - q1) / g
    print("  tau, q1 =", nstr(tau, 12), nstr(q1, 12), " check gamma tau^2-(r-e)tau-delta =", nstr(g * tau**2 - (r - e) * tau - d, 3))
    print("  (K) muS/q1 =", nstr(a / q1, 8), "  (Z) muS/(2 q1) =", nstr(a / (2 * q1), 8), "   <= 1 required")
    Mm = a * e; Bb = e * Mm + a * r**2 + g * d * (r + a + e)
    print("  eps candidates a, rM/L, B/(r^2+e^2+2gd) =", nstr(a, 8), nstr(r * Mm / L, 8), nstr(Bb / (r*r + e*e + 2*g*d), 8),
          "   simple form of (B): delta z*/(2 muS x*) =", nstr(q["B"] / (2 * a), 8), "valid if muS <= r+e:", bool(a <= r + e))

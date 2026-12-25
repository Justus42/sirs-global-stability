"""The five-stage example from the assignment: proved number (>= 3) of endemic equilibria,
under the assumptions of Djaoue et al. 2026 (malaria) and of Okuwa, Inaba, Kuniya 2019."""
from flint import arb, fmpq
from cohort import Cohort, bisect, q

BASE = [("2", "1", "1", "0.001", "1e-5"),
        ("0.3", "0.001", "0.001", "30", "1e-5"),
        ("0.3", "0.001", "30", "0.001", "1e-5"),
        ("1", "0.01", "0.5", "0.001", "1"),
        ("3", "0.001", "0.5", "0.001", "1e-5")]
KAPPA, V, MUV = q("3.1134"), q(2000), q(20)
TESTS = ["0.01", "1", "10", "1000"]
TAILS = {"no transmission after age 6.6": [(None, "0.001", "0.5", "0.001", "0")],
         "last stage continues forever": [(None, "0.001", "0.5", "0.001", "1e-5")]}


def show(x, n=8):
    return x.str(n, radius=False)


print("MALARIA MODEL (Djaoue et al. 2026), ages 0..infinity, mu = 0.01")
for name, tail in TAILS.items():
    C = Cohort(BASE + tail, "0.01")
    G = lambda J: arb(KAPPA) * C.F(J) * arb(V - J) - arb(MUV * J)
    R = arb(KAPPA * V / MUV) * C.F0prime()
    print(f"-- {name}: R = kappa V F'(0)/mu_v = {show(R)}, R0 of the paper (square root) = {show(R.sqrt())}")
    vals = [G(q(t)) for t in TESTS]
    print("   signs of G at", TESTS, ":", ["+" if v > 0 else "-" if v < 0 else "?" for v in vals])
    for lo, hi in zip(TESTS, TESTS[1:]):
        a, b = bisect(G, lo, hi)
        print("   equilibrium J =", show(arb(a), 12))

print("\nMODEL WITHOUT MOSQUITOES (Okuwa, Inaba, Kuniya 2019), J = kappa int h i N da")
print("maximal age 7; on (6.6, 7) any mu with infinite integral, h = 1e-5, so the tail adds at most 4e-6")
C = Cohort(BASE, "0.01")
TAIL = arb(q("2e-6"), q("2e-6"))  # ball [0, 4e-6]
R1 = C.F0prime()
print("Phi(0+) (without tail) =", show(R1))
for k in ("305", "310", "320"):
    G = lambda J: arb(q(k)) * (C.F(J) + TAIL) - arb(q(J))
    pts = ["0.01", "1", "10", "1000"]
    vals = [G(p) for p in pts]
    print(f"kappa = {k}: R0 = {show(arb(q(k)) * R1, 5)} (tail adds < {float(q(k))*1e-5*0.4*0.02:.0e}), signs:",
          ["+" if v > 0 else "-" if v < 0 else "?" for v in vals])

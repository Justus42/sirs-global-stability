"""Example with g = 1 and w = 1/100 at EVERY age: uniqueness still fails (Arb, proved signs).

Phases (length, b): (10, 3/100), (1/10, 100), (18, 1/10000), (1, 1/10000); only the last phase transmits.
Proved: i(a;10)/10 > 1.02 * i(a;1)/1 for every age a of the last phase, hence for every
death rate and every infectiousness supported there, Phi(10) > 1.02 Phi(1).
"""
from flint import arb, arb_mat, fmpq
from cohort import q

G1, W1 = fmpq(1), fmpq(1, 100)
PH = [(q(10), q("3/100")), (q("1/10"), q(100)), (q(18), q("1/10000"))]


def step(J, b, L):
    e = [-J * b, fmpq(0), W1, J * b, -G1, fmpq(0), fmpq(0), G1, -W1]
    return arb_mat(3, 3, [arb(x) * L for x in e]).exp()


def profile(J, pieces=4000):
    J = q(J)
    v = arb_mat(3, 1, [1, 0, 0])
    for L, b in PH:
        v = step(J, b, arb(L)) * v
    for k in range(pieces):
        L = arb(fmpq(2 * k + 1, 2 * pieces), fmpq(1, 2 * pieces))
        yield (step(J, q("1/10000"), L) * v)[1, 0] / arb(J)


P = {J: list(profile(J)) for J in ("1/100000", "1", "10", "1000000")}
fac = arb(q("1.02"))
print("i/J at J = 1  :", min(float(x.mid()) for x in P["1"]), "..", max(float(x.mid()) for x in P["1"]))
print("i/J at J = 10 :", min(float(x.mid()) for x in P["10"]), "..", max(float(x.mid()) for x in P["10"]))
print("Phi(10) > 1.02 Phi(1) pointwise :", all(y > fac * x for x, y in zip(P["1"], P["10"])))
print("Phi(1e-5) > Phi(10) pointwise   :", all(y > x for x, y in zip(P["10"], P["1/100000"])))
print("Phi(1e6) < Phi(1) pointwise     :", all(y < x for x, y in zip(P["1"], P["1000000"])))

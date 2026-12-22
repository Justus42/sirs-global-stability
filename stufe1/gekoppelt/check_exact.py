"""Exact checks: identity (1), the two examples, B0, controls. Runs in seconds."""
import random
from fractions import Fraction as Q

from coupled import EXAMPLES, R2, Coupled, neighbourhood_B0

rnd = random.Random(1)


def frac(lo=1, hi=99):
    return Q(rnd.randint(lo, hi), rnd.randint(1, 99))


def simplex(n=3):
    u = [frac() for _ in range(n)]
    return [v / sum(u) for v in u]


def random_system():
    s = [simplex(), simplex()]
    return ([[frac(), frac()], [frac(), frac()]], *([s[i][c] for i in R2] for c in range(3)))


def random_state(scale=1):
    s = [simplex(), simplex()]
    return [s[i][0] * scale for i in R2], [s[i][1] for i in R2]


ok = wrong = 0
for _ in range(500):
    S = Coupled(*random_system(), (frac() / 99, frac() / 99))
    y, z = random_state()
    ok += S.vdot(y, z) == S.minus_q(y, z)
    S.m[0] += Q(1, 1000)  # control: a tampered formula has to be noticed
    wrong += S.vdot(y, z) != S.minus_q(y, z)
print(f"identity (1): {ok} of 500 exact; tampered formula noticed: {wrong} of 500")

for name, (W, x, y, z, mu, eta) in EXAMPLES.items():
    S = Coupled(W, x, y, z, mu)
    holds, minors, lows = S.condition_B(eta)
    print(f"\n{name}: W={[[str(v) for v in r] for r in W]} gamma={[str(v) for v in S.gamma]} "
          f"delta={[str(v) for v in S.delta]} x*={x[0]} y*={y[0]} z*={z[0]} mu={mu[0]} eta={eta}")
    print("  det W =", S.W[0][0] * S.W[1][1] - S.W[0][1] * S.W[1][0], " p =", [str(v) for v in S.p])
    print("  condition B:", holds, "; smallest minors", *["%.3g" % float(v) for v in minors],
          "; four numbers", *["%.3g" % float(v) for v in lows])
    worst = max(S.vdot(*random_state(10 ** -rnd.randint(0, 9))) for _ in range(2000))
    print("  largest V' in 2000 exact random states:", "%.3g" % float(worst))

# Positive control: rank one, equal gamma. gamma equal means x1* a1 b.y*/y1* = x2* a2 b.y*/y2*.
good = 0
for _ in range(300):
    b, s = [frac(), frac()], [simplex(), simplex()]
    a = [s[i][1] / s[i][0] for i in R2]
    W = [[a[i] * b[j] for j in R2] for i in R2]
    x, y, z = ([s[i][c] for i in R2] for c in range(3))
    S = Coupled(W, x, y, z, (0, 0))
    assert S.gamma[0] == S.gamma[1] and S.m == [0, 0]
    good += neighbourhood_B0(W, x, y, z)[0]
print(f"\nrank one, equal gamma: B0 holds in {good} of 300")

# B0 on perturbed rank-one systems, then V' at exact states
inside = bad = 0
while inside < 200:
    b, s = [frac(), frac()], [simplex(), simplex()]
    a = [s[i][1] / s[i][0] for i in R2]
    e = Q(1, 10 ** rnd.randint(2, 4))
    W = [[a[i] * b[j] * (1 + e * rnd.randint(-9, 9)) for j in R2] for i in R2]
    x, y, z = ([s[i][c] for i in R2] for c in range(3))
    holds, kappa = neighbourhood_B0(W, x, y, z)
    if not holds or W[0][0] * W[1][1] == W[0][1] * W[1][0]:
        continue
    inside += 1
    I = [sum(W[i][j] * y[j] for j in R2) for i in R2]
    S = Coupled(W, x, y, z, [kappa / v for v in I])
    for r in range(40):
        ys, zs = random_state(10 ** -(r % 10))
        if r % 4 == 0:
            zs = z
        if r % 3 == 0:
            ys = [ys[0], ys[1] * Q(1, 10 ** 6)] if r % 2 else [Q(0), ys[1]]
        bad += S.vdot(ys, zs) >= 0
print(f"B0 with det W != 0: {inside} systems, 40 exact states each, V' >= 0 at {bad} states")

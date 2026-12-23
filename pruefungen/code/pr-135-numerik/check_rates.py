"""Task 1 and 5: rates, R0, equilibrium, conditions, linear stability of the equilibrium."""
import csv
import json
import os

import mpmath as mp

from model import HERE, conditions, derived, equilibrium, load

mp.mp.dps = 60
n, M, C, wM, wC = load()
eq = equilibrium(M, C, wM, wC)
with open(os.path.join(HERE, "input", "rates_n400.txt")) as f:
    given = json.load(f)

print("all rates positive:", all(v > 0 for c in (M, C) for v in c.values()) and wM > 0 and wC > 0)
rM, rC = derived(M)[0], derived(C)[0]
R0 = mp.sqrt(wM * wC / (rM * rC))
print("R0 =", mp.nstr(R0, 17), " stated", given["R0"])
print("1/(x_M* x_C*) - R0^2 =", mp.nstr(1 / (eq["M"][0] * eq["C"][0]) - R0**2, 5))
for name, c in (("M", M), ("C", C)):
    x, y, z = eq[name]
    F = eq[name + "_F"]
    res = (c["muS"] * (1 - x) - x * F + c["delta"] * z, x * F - (c["gamma"] + c["muI"]) * y,
           c["gamma"] * y - (c["delta"] + c["muR"]) * z)
    print(f"{name}: x*, y*, z* =", *(mp.nstr(v, 17) for v in eq[name]), " F* =", mp.nstr(F, 17))
    print("   largest residual", mp.nstr(max(abs(v) for v in res), 3), " relative difference to the stated values",
          mp.nstr(max(abs(v / mp.mpf(given[name][k]) - 1) for v, k in zip((x, y, z, F), ("xs", "ys", "zs", "F"))), 3))
    ratio = conditions(c, x, F)
    print("   left/right side:", {k: mp.nstr(v, 6) for k, v in ratio.items()},
          " satisfied:", [k for k, v in ratio.items() if v < 1])

with open(os.path.join(HERE, "input", "start_n400.csv")) as f:
    start = [[mp.mpf(v) for v in row] for row in list(csv.reader(f))[1:]]
print("start: rows", len(start), " smallest value", mp.nstr(min(min(r) for r in start), 6),
      " largest total population M", mp.nstr(max(sum(r[:3]) for r in start), 8))

# Linearisation in relative variables (p, v, u); Fourier modes over the ring decouple into 6x6 blocks.
mp.mp.dps = 40


def block(theta):
    A = mp.zeros(6, 6)
    for off, name, c in ((0, "M", M), (3, "C", C)):
        x, y, z = eq[name]
        F = eq[name + "_F"]
        r, e = c["gamma"] + c["muI"], c["delta"] + c["muR"]
        other = 4 if off == 0 else 1
        coupling = mp.expjpi(-2 * theta) if off == 0 else 1
        A[off, off] = -(c["muS"] + F)
        A[off, off + 2] = c["delta"] * z / x
        A[off, other] -= F * coupling
        A[off + 1, off] = r
        A[off + 1, off + 1] = -r
        A[off + 1, other] += r * coupling
        A[off + 2, off + 1] = e
        A[off + 2, off + 2] = -e
    return A


worst = []
for k in range(n // 2 + 1):
    ev = mp.eig(block(mp.mpf(k) / n), left=False, right=False)
    worst.append((max(mp.re(v) for v in ev), k))
worst.sort(reverse=True)
print("equilibrium: largest real parts (mode k):", [(mp.nstr(a, 8), k) for a, k in worst[:4]])
print("equilibrium linearly stable:", worst[0][0] < 0)

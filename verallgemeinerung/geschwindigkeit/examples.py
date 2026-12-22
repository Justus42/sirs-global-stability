"""Illustration for one city: time and number of waves until the swing has halved. Not a medical statement."""
import math
import numpy as np
from model import *

inf = 7.0
print("mean infectious time 7 days; halving time in days / period in days / waves until halving")
print("immunity      " + "".join(f"R0={R:<22}" for R in (1.2, 1.5, 2, 3, 5, 10)))
for name, im in (("3 months", 91), ("1 year", 365), ("3 years", 1095), ("10 years", 3650)):
    row = []
    for R0 in (1.2, 1.5, 2, 3, 5, 10):
        ga, de = 1 / inf, 1 / im
        a, w = one_city(ga * de * (R0 - 1) / (ga + de), ga, de)
        half = math.log(2) / a
        row.append(f"{half:.0f} / {2 * math.pi / w:.0f} / {half * w / 2 / math.pi:.2f}" if w else f"{half:.0f} / no waves")
    print(f"{name:10s} (max {math.log(2) / 2 / math.pi * math.sqrt(im / inf):.2f} waves) " + "  ".join(f"{s:22s}" for s in row))

for name, im in (("3 months", 91), ("1 year", 365), ("10 years", 3650)):
    ga, de = 1 / inf, 1 / im
    fc = de + 2 * ga + 2 * math.sqrt(ga * (ga + de))             # oscillation ends: (f - de)^2 = 4 f ga
    a = [one_city(fc * k, ga, de)[0] for k in (.9, 1, 1.1)]
    print(f"{name}: higher R0 settles faster only up to R0 = {1 + fc * (ga + de) / (ga * de):.1f} (a* at 0.9, 1, 1.1 times this force: " + " ".join(f"{v:.4f}" for v in a) + ")")

rng = np.random.default_rng(4)
bad = worst = 0
for _ in range(200000):
    ga, de, R0 = np.exp(rng.normal(0, 3, 3)) + np.array([0, 0, 1])
    a, w = one_city(ga * de * (R0 - 1) / (ga + de), ga, de)
    q = w / a / math.sqrt(ga / de)
    worst = max(worst, q)
    bad += q > 1 + 1e-9
print(f"one city, 200000 random rates: omega/a > sqrt(ga/de) in {bad} cases, largest ratio {worst:.6f}")

print("\nThe wave bound is for one city only. One-way ring of n equal cities, ga = 1, de = 0.01, R0 = 1.05, slowest mode:")
for n in (1, 80, 320):
    P = dict(W=np.roll(np.eye(n), 1, axis=0) * 1.05, ga=np.ones(n), de=np.full(n, .01))
    l = np.linalg.eigvals(jacobian(P))
    m = l[np.abs(l.real - l.real.max()) < 1e-9]
    print(f"  n={n}: |Im|/|Re| = {np.abs(m.imag).max() / -m.real.max():.2f}, sqrt(ga/de) = 10")

print("\nBound constant with initial deviation: one city, ga=1, R0=3; largest distance(t) e^(eta t)/distance(0) for tiny deviations, eta = min(f, de)")
from scipy.linalg import expm
for de in (.3, .03, .003):
    P = dict(W=np.array([[3.]]), ga=np.ones(1), de=np.array([de]))
    J, eta = jacobian(P), min(force(P)[0], de)
    S = np.array([[-1, -1], [1, 0], [0, 1]])         # (x, y, z) from (y, z)
    best = 0
    for th in np.linspace(0, np.pi, 91):
        v = np.array([np.cos(th), np.sin(th)])
        for t in np.linspace(0, 4 / math.sqrt(de), 81):
            best = max(best, np.abs(S @ expm(J * t) @ v).max() * math.exp(eta * t) / np.abs(S @ v).max())
    print(f"  de={de}: {best:.3f}")

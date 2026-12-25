"""Floating point: cases showing that the hypotheses of Theorems 1 and 2 cannot be dropped, and milder
contrasts with seven steps.  The cases come from the review (pruefungen/pr-278.md); recomputed here with steps.py."""
import numpy as np
from scipy.linalg import expm
from scipy.optimize import root
from steps import eigenvalue, char, r0

STEPS = [1, 1, 73]


def ramps(m=80):
    """H = 1, 20, 1 with linear ramps on 0.5-1.5 and 1.5-2.5 and a linear fall to 0 on 70-75 (m steps per ramp)."""
    mid = (np.arange(m) + .5) / m
    d = np.concatenate([[.5], np.full(2 * m, 1 / m), [67.5], np.full(m, 5 / m)])
    return d, np.concatenate([[1], 1 + 19 * mid, 20 - 19 * mid, [1], 1 - mid])


def usual(name, z0, d, lam, H, w, g=52.):
    n = len(d)
    a = (d, list(lam), [g] * n, [w] * n, list(H))
    z, ok = eigenvalue(z0, *a)
    ok = ok and abs(char(z, *a)) < 1e-9
    print(f"{name}: z = {z:.4f}  R0 = {r0(*a):.3f}  {'ok' if ok else 'NO ROOT'}", flush=True)
    return z


def char_k(z, d, lam, g, w, H):
    """Variant K: s' = -lam s + w(1-s), i' = lam s - g i.  State 1, s, i, p = -ds, j = di, int H i, int H j."""
    y = np.zeros(7, complex)
    y[:2] = 1
    for D, l, G, W, h in zip(d, lam, g, w, H):
        A = np.zeros((7, 7), complex)
        A[1, 0], A[1, 1] = W, -l - W
        A[2, 1], A[2, 2] = l, -G
        A[3, 1], A[3, 3] = l, -l - W - z
        A[4, 1], A[4, 3], A[4, 4] = l, -l, -G - z
        A[5, 2] = A[6, 4] = h
        y = expm(A * D) @ y
    return y[6] / y[5] - 1


print("Theorem 2 without its hypotheses: b constant, 10 years of immunity, one week")
usual("  H = 1,10,1 on 0-1, 1-2, 2-75", .03 + 3.2j, STEPS, [.2] * 3, [1, 10, 1], .1)
usual("  H = 1,20,1", .12 + 3.2j, STEPS, [.2] * 3, [1, 20, 1], .1)
for m in (40, 80):
    d, H = ramps(m)
    usual(f"  H = 1,20,1 with one-year ramps ({m} steps each)", .05 + 3.24j, d, [.2] * len(d), H, .1)
print("same ramps, shorter infection: nearest eigenvalue to the predicted frequency")
d, H = ramps(80)
b = np.ones(len(d))
s, S, I = 1., 0., 0.
for D, h in zip(d, H):                        # A = int H s0, scale c = int H s0 (steady state of the limit model)
    s1 = 1 / 3 + (s - 1 / 3) * np.exp(-.3 * D)
    I += h * (D / 3 + (s - 1 / 3) * (1 - np.exp(-.3 * D)) / .3)
    s = s1
# with b = 1: A = 1 after scaling, B = (H(0) + w int H) / int H s0
B = (1 + .1 * float(np.dot(d, H))) / I
print(f"  limit eps -> 0: Re z = -B/(2A) = {-B / 2:.4f}")
for g in (52., 104., 208., 416., 832.):
    usual(f"  infection {365 / g:.2f} days", -B / 2 + 1j * np.sqrt(.2 * g), d, [.2] * len(d), H, .1, g)

print("b = H (same groups susceptible and infectious), 10 years, one week")
usual("  5,1,30,1 on 0-0.9, 0.9-1.5, 1.5-1.6, 1.6-75", .27 + 2.98j, [.9, .6, .1, 73.4],
      [.5, .1, 3., .1], [5, 1, 30, 1], .1)

print("variant K, h*pi constant, recovery slower in the second group (g = 104, 26, 104), 10 years, b = 4,3,1")
a = ([2, 2, 71], [.12, .09, .03], [104, 26, 104], [.1] * 3, [1] * 3)
f = lambda v: [char_k(complex(*v), *a).real, char_k(complex(*v), *a).imag]
sol = root(f, [.05, 1.74], tol=1e-12)
print(f"  z = {complex(*sol.x):.4f}  {'ok' if abs(char_k(complex(*sol.x), *a)) < 1e-9 else 'NO ROOT'}")

print("milder contrasts, seven steps, one week")
d10 = [1.28, .24, 1.36, 1.28, .24, 1.2]
usual("  factor 2.75, 10 years", .03 + 2.15j, d10 + [75 - sum(d10)],
      [.07 * x for x in (2.75, 1, 1.8, 2.75, 1, 2.2, 1)], [1, 1, 2.75, 1, 1, 2.75, 1], .1)
d2 = [.675, .225, .729, .738, .225, .657]
usual("  factor 7, 2 years", .03 + 3.3j, d2 + [75 - sum(d2)],
      [.111 * x for x in (7, 1, 3.5, 7, 1, 3.55, 1)], [1, 1, 7, 1, 1, 7, 1], .5)

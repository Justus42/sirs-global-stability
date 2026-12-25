"""Nonlinear simulation of the examples (floating point): do solutions settle or keep oscillating?
Implicit midpoint rule along cohorts, da = dt = 1/200 year, J extrapolated to the half step."""
import sys
import numpy as np
from steps import EXAMPLES, example, integrals

name, start, years = sys.argv[1], sys.argv[2], int(sys.argv[3])
d, b, H, w, g, J = EXAMPLES[name]
m = 200
dt = 1 / m
n = int(round(sum(d) * m))
a = (np.arange(n) + .5) * dt
k = np.searchsorted(np.cumsum(d), a)
ba, Ha = np.array(b, float)[k], np.array(H, float)[k]
h = Ha * J / integrals(0, *example(name))[0].real * dt


def advance(s, i, lam):
    """One implicit midpoint step of s' = -lam s + w(1-s-i), i' = lam s - g i."""
    a11, a12, a21, a22 = -(lam + w) * dt / 2, -w * dt / 2, lam * dt / 2, -g * dt / 2
    r1 = s + a11 * s + a12 * i + w * dt
    r2 = i + a21 * s + a22 * i
    det = (1 - a11) * (1 - a22) - a12 * a21
    return ((1 - a22) * r1 + a12 * r2) / det, (a21 * r1 + (1 - a11) * r2) / det


def cohort(J):
    s, i = np.empty(n), np.empty(n)
    x, y = 1., 0.
    for q in range(n):
        x, y = advance(x, y, J * ba[q])
        s[q], i[q] = x, y
    return s, i


s, i = cohort(J)
if start == "near":
    i = i * 1.02
else:
    s, i = np.ones(n) * .9, np.ones(n) * 1e-3
P = h @ i
Pold, out = P, []
for t in range(years * m):
    Jm = max(1.5 * P - .5 * Pold, 0)
    s1, i1 = advance(np.r_[1., s[:-1]], np.r_[0., i[:-1]], Jm * ba)
    s, i, Pold, P = s1, i1, P, h @ i1
    out.append(P)
x = np.array(out) / J
print(f"{name}, start {start}: J/J* minimum, maximum per block of {years // 10} years")
for q in np.array_split(x, 10):
    print(f"   {q.min():.4g}  {q.max():.4g}")
z = x[-60 * m:]
pk = np.flatnonzero((z[1:-1] > z[:-2]) & (z[1:-1] >= z[2:]) & (z[1:-1] > 1)) / m
print("   last 60 years: distances between peaks above J* [years]:", np.round(np.diff(pk), 2))

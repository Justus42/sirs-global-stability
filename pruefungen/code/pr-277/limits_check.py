"""Interval arithmetic check (mpmath.iv) of the schedules printed by limits.cpp: is |j| > i really violated at that g/w?

One cohort, constant g = c, w = 1, infection pulses z_k with sigma_k = +1 or -1 and waits t_k, sum of waits <= T.
The state after each pulse / wait is an explicit formula.  Pulses are limits of short infection periods of finite height and all
quantities depend continuously on them, so a strict violation also holds for some bounded lambda, hence (BEWEIS.md, Theorem B
argument for sigma = 1, Theorem 3 for general sigma) several equilibria exist at this g/w and life span T.
This proves UPPER bounds for the limit only.   Usage: limits_check.py limits.txt
"""
import sys
from mpmath import iv, mpf

iv.prec = 120
I = iv.mpf


def after_pulses(c, z, t, sg):
    """(i, j) after every pulse"""
    s, i, r, j, q = I(1), I(0), I(0), I(0), I(0)          # q = rho = delta r
    out = []
    for k in range(len(z)):
        e, p = iv.exp(-z[k]), j + q
        i, j, s = i + s * (1 - e), j - p * (1 - e) + sg[k] * z[k] * e * s, s * e
        out.append((i, j))
        if k < len(t):
            eg, ew = iv.exp(-c * t[k]), iv.exp(-t[k])
            h = c * (ew - eg) / (c - 1)
            i0, r0 = i, r
            i, r, j, q = i * eg, i * h + r * ew, j * eg, j * h + q * ew
            s += i0 * (1 - eg - h) + r0 * (1 - ew)
    return out


rows = {}
for line in open(sys.argv[1]):
    f = line.split()
    T, free, n, c = float(f[0]), int(f[1]), int(f[2]), float(f[3])
    v = [float(x) for x in f[5:]]
    if (T, free) not in rows or c < rows[T, free][0]:
        rows[T, free] = c, v[:n], v[n:2 * n - 1], v[2 * n - 1:]
print("life span / immunity | kind | violation proved at g/w | (i - |j|)/i there lies in")
for (T, free), (c, z, t, sg) in sorted(rows.items()):
    sg = [1 if x > 0 else -1 for x in sg]                 # extreme signs, j is linear in sigma
    t = [I(repr(x)) for x in t]
    scale = I(repr(T)) / sum(t)                           # total exactly T
    t = [x * scale for x in t]
    c = I(int(c * 1000) + 3) / 1000                       # rounded up
    ds = [(i - abs(j)) / i if free else (i - j) / i for i, j in after_pulses(c, [I(repr(x)) for x in z], t, sg)]
    d = min(ds, key=lambda x: x.b)                        # the violation can come before the last pulse
    ok = d.b < 0
    print(f"{T:10g}  {'network ' if free else 'one city'}  {float(mpf(c.mid)):8.3f}   [{float(mpf(d.a)):.4e}, {float(mpf(d.b)):.4e}]  {'proved' if ok else 'NOT PROVED'}")

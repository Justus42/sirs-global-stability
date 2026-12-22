"""Two cities, each stable on its own, unstable together (three stages).  Rational arithmetic only.

The parameters come from the review pruefungen/pr-047.md (finding 1).  This program was written without looking at
the code of that review: characteristic polynomial by Faddeev-LeVerrier, root count by the Routh array.
"""
from fractions import Fraction as Q
from math import isqrt

from three_stages import char_poly


def right_half_plane_roots(p):
    """Number of roots with positive real part of p (highest degree first); fails on a zero pivot."""
    rows = [list(p[0::2]), list(p[1::2])]
    while len(rows) < len(p):
        a, b = rows[-2], rows[-1] + [Q(0)] * (len(rows[-2]) - len(rows[-1]))
        assert b[0] != 0
        rows.append([a[j + 1] - a[0] / b[0] * b[j + 1] for j in range(len(a) - 1)])
    first = [r[0] for r in rows]
    assert all(v != 0 for v in first)                  # then there is no root on the imaginary axis either
    return sum((v > 0) != (w > 0) for v, w in zip(first, first[1:]))


def root(v):
    """Exact square root of a rational number; fails if it is irrational."""
    r = Q(isqrt(v.numerator), isqrt(v.denominator))
    assert r * r == v
    return r


def equilibrium(W, g, d):
    """Endemic equilibrium for W_ij = w_i (the same row entry for both cities) or one city, common rates."""
    n, k = len(W), 1 + g * sum(1 / r for r in d)
    if n == 1:
        h = (W[0][0] - g) / (k * W[0][0])               # h = sum of all y
    else:
        w, v = W[0][0], W[1][0]
        # sum_i w_i/(g + k w_i h) = 1 is a quadratic a h^2 + b h + c = 0 with c < 0 < a
        a, b, c = k * k * w * v, k * (g * (w + v) - 2 * w * v), g * g - g * (w + v)
        h = (-b + root(b * b - 4 * a * c)) / (2 * a)
    f = [row[0] * h for row in W]
    y = [fi / (g + k * fi) for fi in f]
    x = [g * yi / fi for yi, fi in zip(y, f)]
    z = [[g * yi / r for r in d] for yi in y]
    for i in range(n):                                  # all equations of the model
        assert x[i] > 0 and y[i] > 0 and x[i] + y[i] + sum(z[i]) == 1
        assert sum(W[i][j] * y[j] for j in range(n)) == f[i] and x[i] * f[i] == g * y[i]
    return x, y, f


def jacobian(W, g, d):
    """Coordinates (y, z_1, ..., z_m) city after city, x eliminated."""
    n, m = len(W), len(d)
    x, _, f = equilibrium(W, g, d)
    J = [[Q(0)] * (n * (m + 1)) for _ in range(n * (m + 1))]
    for i in range(n):
        o = i * (m + 1)
        for j in range(n):
            J[o][j * (m + 1)] += x[i] * W[i][j]
        for k in range(m + 1):
            J[o][o + k] -= f[i]
        J[o][o] -= g
        for k in range(1, m + 1):
            J[o + k][o + k - 1] += g if k == 1 else d[k - 2]
            J[o + k][o + k] -= d[k - 1]
    return J


def count(W, g, d):
    return right_half_plane_roots(char_poly(jacobian(W, g, d)))


if __name__ == "__main__":
    for poly, expected in [((1, 6, 11, 6), 0), ((1, 2, -5, -6), 1), ((1, 1, 3, -5), 1), ((1, -1, 3, 5), 2)]:
        assert right_half_plane_roots([Q(c) for c in poly]) == expected
    g, w1, w2 = Q(200), Q(104), Q(134909316480, 1143300031)
    three, two = [Q(1)] * 3, [Q(2, 3)] * 2
    pair = [[w1, w1], [w2, w2]]
    print(f"gamma={g}, contacts split equally between the two cities: w1={w1}, w2={w2} = {float(w2):.4f}")
    for name, w in (("city 1", w1), ("city 2", w2)):
        n = count([[2 * w]], g, three)
        print(f"{name} alone with all its contacts: R0={float(2 * w / g):.4f}, roots with positive real part: {n}")
        assert n == 0
    n = count(pair, g, three)
    _, y, _ = equilibrium(pair, g, three)
    print(f"pair: R0={float((w1 + w2) / g):.4f}, y1+y2={sum(y)}, roots with positive real part: {n}")
    assert n == 2
    n = count(pair, g, two)
    print(f"same pair, two stages with the same mean duration 3: roots with positive real part: {n}")
    assert n == 0

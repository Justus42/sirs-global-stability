"""The identity for V', logarithms as free symbols. Fully symbolic for 1 and 2 cities; for 3 to 7
cities exact rational evaluation at random points, including W_ii = 0 and one-way rings."""
import random
from fractions import Fraction as Q

import sympy as sp

from pr024_common import balance_weights, terms

CONTROLS = ["V: weight z* instead of y*", "V: square in x", "formula: 1-x* instead of 1-x", "c = 1"]


def sym(name, n):
    return list(sp.symbols(f"{name}1:{n + 1}", positive=True))


# the one-city equation of step 3, on its own
s, u, X, a, b = sp.symbols("s u X a b", positive=True)  # a = ln s, b = ln u
lhs = a - u * (1 - 1 / s) + b * (X * (s - 1) + (1 - X) * (u - 1))
rhs = (1 - X * s) * (u / s - 1 - b + a) + (1 - X) * (u * b - u + 1) + X * (s * a - s + 1)
print("step 3, symbolic difference:", sp.simplify(sp.expand(lhs - rhs)))

for n in (1, 2):
    W = [[sp.Symbol(f"W{i}{j}", positive=True) for j in range(n)] for i in range(n)]
    xs, ys, x, z = sym("xs", n), sym("ys", n), sym("x", n), sym("z", n)
    zs = [1 - xs[i] - ys[i] for i in range(n)]
    c = [sp.Integer(1)] if n == 1 else [W[1][0] * xs[1] * ys[0], W[0][1] * xs[0] * ys[1]]
    ls, lu, lv = sym("ls", n), sym("lu", n), sym("lv", n)
    for control in [None] + CONTROLS:
        if control == "c = 1" and n == 1:
            continue
        cc = [sp.Integer(1)] * n if control == "c = 1" else c
        d, r = terms(W, xs, ys, zs, cc, x, z, ls, lu, lv, control)
        poly = sp.expand(d - r)
        bad = 0
        zero = {t: 0 for t in ls + lu + lv}
        parts = [poly.subs(zero)] + [sp.diff(poly, t) for t in ls + lu + lv]
        bad = sum(sp.cancel(sp.together(p)) != 0 for p in parts)
        print(f"{n} cities, symbolic, {control or 'as claimed'}: {bad} of {len(parts)} parts differ")

rng = random.Random(24)


def frac(hi=10**6):
    return Q(rng.randint(1, hi), rng.randint(1, hi))


def simplex():
    p = [rng.randint(1, 10**6) for _ in range(3)]
    return [Q(q, sum(p)) for q in p]


def pattern(n, kind):
    ring = [[int(j == (i + 1) % n) for j in range(n)] for i in range(n)]
    if kind == "one-way ring":
        return ring
    p = 1.0 if kind == "full" else 0.3
    return [[int(ring[i][j] or (rng.random() < p and not (kind == "zero diagonal" and i == j)))
             for j in range(n)] for i in range(n)]


for control in [None] + CONTROLS:
    total = wrong = minc = 0
    for n in range(2, 8):
        for kind in ("full", "sparse", "zero diagonal", "one-way ring"):
            for _ in range(10):
                P = pattern(n, kind)
                W = [[P[i][j] * frac() for j in range(n)] for i in range(n)]
                eq, st = [simplex() for _ in range(n)], [simplex() for _ in range(n)]
                xs, ys, zs = map(list, zip(*eq))
                x, _, z = map(list, zip(*st))
                c = balance_weights(W, xs, ys)
                assert all(q > 0 for q in c)
                if control == "c = 1":
                    c = [Q(1)] * n
                logs = [[frac() - frac() for _ in range(n)] for _ in range(3)]
                d, r = terms(W, xs, ys, zs, c, x, z, *logs, control)
                total, wrong = total + 1, wrong + (d != r)
    print(f"2-7 cities, exact rationals, {control or 'as claimed'}: {wrong} of {total} differ")

# reducible W: city 1 infects city 2 only. Then no positive c exists.
W = [[Q(2), Q(0)], [Q(1), Q(1)]]
print("reducible W, c =", [str(q) for q in balance_weights(W, [Q(1, 3)] * 2, [Q(1, 3)] * 2)])

"""Numerical cross-checks for BEWEIS.md, sections 2 to 4.  A hint, not a proof.

1. The substitution (S, I) -> u is an identity: checked with random fractions, including vaccination.
2. Ratio criterion: two different vectors u, u' can both be equilibria for some contact rates if and only if
   min r <= r_i x_i / x'_i <= max r for all i.  Random search for n = 2 and 3 must find nothing,
   the same search for n = 4 must find examples (positive control) with the sign pattern - + + - of u' - u.
3. Direct search: random models with three groups, equilibria counted with Newton's method.
   Positive control: the same search around Example 1.
"""
import random
from fractions import Fraction as Q

import numpy as np

from certificate import guesses
from examples import build


def identity(rng, n):
    r = lambda: Q(rng.randint(1, 50), rng.randint(1, 50))
    d, th, g, J = ([r() for _ in range(n)] for _ in range(4))
    phi = Q(rng.randint(0, 9), 10)
    s, p, Qi, S, I = 1 - phi, Q(0), 1 - phi, [], []
    for i in range(n):
        s = d[i] * s / (d[i] + th[i] + J[i])
        p = (J[i] * s + d[i] * p) / (d[i] + g[i])
        S.append(s)
        I.append(p)
    x_old, w, ok = Q(1), Q(0), True
    for i in range(n):
        q = d[i] / (d[i] + th[i])
        Qi *= q
        x = S[i] / Qi
        u = x_old - x
        w = d[i] / (d[i] + g[i]) * (w + Qi / q * u)          # I_i as a nonnegative combination of u_1..u_i
        ok &= J[i] == d[i] / q * u / x and w == I[i]
        x_old = x
    return ok


def ratio_search(n, m, seed):
    rng = np.random.default_rng(seed)
    hits, patterns = 0, set()
    for _ in range(m // 200000):
        u = np.exp(rng.uniform(-7, 0, (200000, n)))
        u *= rng.uniform(.05, .999, (200000, 1)) / u.sum(1, keepdims=True)
        r = np.exp(rng.normal(0, 1, (200000, n)) * rng.choice([.05, .5, 1.5], (200000, 1)))
        v = u * r
        keep = v.sum(1) < 1
        u, v, r = u[keep], v[keep], r[keep]
        t = r * (1 - np.cumsum(u, 1)) / (1 - np.cumsum(v, 1))
        good = (t.min(1) >= r.min(1)) & (t.max(1) <= r.max(1))
        hits += int(good.sum())
        for row in (v - u)[good]:
            patterns.add("".join("+" if a > 0 else "-" for a in row))
    return hits, patterns


def model(rng, n):
    N = [Q(rng.choice([1, 2, 5, 10, 20, 40])) for _ in range(n)]
    lam = [[Q(round(10 ** rng.uniform(-1, 3), 3)) if rng.random() < .6 else Q(0) for _ in range(n)] for _ in range(n)]
    return build("random", N, [0] * (n - 1), [0] * n, 0, [rng.choice([2, 10, 26, 50])] * n, lam)


def main():
    rng = random.Random(3)
    a = all(identity(rng, n) for n in range(1, 7) for _ in range(200))
    print("1. substitution, 1200 exact random cases:", a)
    two, three = ratio_search(2, 10 ** 7, 1), ratio_search(3, 2 * 10 ** 7, 2)
    four = ratio_search(4, 10 ** 7, 3)
    print("2. ratio criterion, hits: n = 2:", two[0], "  n = 3:", three[0], "  n = 4:", four[0], sorted(four[1]))
    counts = [len(guesses(model(rng, 3), 40)) for _ in range(500)]
    print("3. 500 random models with three groups, largest number of equilibria found:", max(counts),
          "  models with one:", counts.count(1))
    hits = 0
    for _ in range(100):
        f = lambda v: Q(round(v * 10 ** rng.uniform(-.2, .2), 2))
        ex = build("near", [15, 10, 35, 15], [0] * 3, [0] * 4, 0, [26] * 4,
                   [[0, 0, 0, f(140)], [0, f(52), 0, 0], [0, f(150), 0, 0], [0, 0, 0, f(180)]])
        hits += len(guesses(ex, 60)) == 3
    print("   positive control, 100 random models around Example 1, with three equilibria:", hits)
    good = a and two[0] == three[0] == 0 and four[0] > 0 and max(counts) == 1 and hits > 0
    print("ALL CHECKS PASSED" if good else "FAILED")


if __name__ == "__main__":
    main()

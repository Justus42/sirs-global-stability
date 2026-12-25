#!/usr/bin/env python3
"""Exact check (fractions) of section 2 of todesfaelle-lockern-lean/BEWEIS.md on random cities.

Written from the formulas in the text, without the Lean files. Every line of the tables is an assertion.
`f` is chosen first and `d` (loss of immunity) solved from (nu - f)(d + dZ - f) = d nu, so all numbers are rational.
"""
from fractions import Fraction as F
import random

random.seed(5)


def rate(zero=0.2):
    return F(0) if random.random() < zero else F(random.randint(1, 40), random.randint(1, 40))


N, no_recovery, equal = 20000, 0, 0
for _ in range(N):
    nu, dZ = F(random.randint(1, 40), random.randint(1, 9)), F(random.randint(1, 40), random.randint(1, 9))
    f = min(nu, dZ) * F(random.randint(1, 99), 100)
    d = (nu - f) * (dZ - f) / f
    dA, dY = dZ + rate(), dZ + rate()          # the condition of the theorem, often with equality
    al, mu, ka, ga = rate(0), rate(0), rate(), rate()
    p = random.choice([F(0), F(1), F(random.randint(1, 99), 100)])
    no_recovery += ga == 0
    equal += dA == dZ or dY == dZ
    k = d / (d + dZ - f)
    assert 0 < f < min(nu, dZ) and 0 < k < 1 and k * nu == nu - f
    mu1, nu1, d1, ka1, ga1 = mu + f, nu - f, d + dZ - f, k * ka, k * ga
    dA1, dY1 = dA - f + (1 - k) * ka, dY - f + (1 - k) * ga
    assert min(mu1, nu1, d1, ka1, ga1, dA1, dY1) >= 0 and d1 == d / k
    # the total rates of leaving x, a, y, z
    assert mu1 + nu1 == mu + nu and al + ka1 + mu1 + dA1 == al + ka + mu + dA
    assert ga1 + mu1 + dY1 == ga + mu + dY and d1 + mu1 == d + mu + dZ
    # births: factor c of the size, fraction q of vaccinated newborn
    c, q = (1 + f / mu) / (1 - p + k * p), k * p / (1 - p + k * p)
    assert mu1 * (1 - q) == c * mu * (1 - p) and mu1 * q == c * k * mu * p and 0 <= q <= 1 and c > 0
    # (I1) and (I2+) become the two inequalities of the old condition (B), multiplied by k
    right, right1 = ka * (ga + dY) + al * ga, ka1 * (ga1 + dY1) + al * ga1
    assert right1 - ka1 * (al + ka1 + dA1) == k * (right - ka * (al + ka + dA))
    assert right1 - ka1 * d1 == k * (right - ka * (d + dZ))
print(f"{N} cities, all identities exact; {no_recovery} with gamma = 0, {equal} with dZ = dA or dZ = dY")

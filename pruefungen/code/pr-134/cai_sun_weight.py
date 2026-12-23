"""Cai, Sun 2024 (doi 10.12677/pm.2024.145165), Theorem 3: checks in floating point, not a proof.

1. The printed R0 for gamma = 0 against the one of Lemma 1, in the example of the literature note.
2. V = c1 V1 + c2 V2 + V3 with the printed weight c1 = c2, which depends on I: one state where V increases.
3. How often the printed final inequality fails in a random sample.
"""
import math
import random


def g(x):
    return x - 1 - math.log(x)


def field(p, S, A, I):
    mu, nu, al, dA, dI, bA, bI, c = p
    force = bA * A / (1 + c * A) + bI * I / (1 + c * I)
    return mu - force * S - (mu + nu) * S, force * S - (al + dA + mu) * A, al * A - (dI + mu) * I


def printed_r0(p):
    mu, nu, al, dA, dI, bA, bI, c = p
    return (bA * (dI + mu) + al * bI) / ((dI + mu) * (al + dA + mu))


def equilibrium(p):
    """Bisection in A for S from S' = 0 equal to S from A' = 0; None if there is no equilibrium."""
    mu, nu, al, dA, dI, bA, bI, c = p
    k = al / (dI + mu)
    per_a = lambda A: bA / (1 + c * A) + bI * k / (1 + c * k * A)
    gap = lambda A: mu / (A * per_a(A) + mu + nu) - (al + dA + mu) / per_a(A)
    lo, hi = 1e-12, 1.0
    if gap(lo) <= 0:
        return None
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if gap(mid) > 0 else (lo, mid)
    return (al + dA + mu) / per_a(lo), lo, k * lo


def weight(p, e, I):
    return p[2] * e[1] * (1 + p[7] * g(I / e[2]) * e[2]) / (e[2] * e[0] * p[6])


def lyapunov(p, e, S, A, I):
    return weight(p, e, I) * (e[0] * g(S / e[0]) + e[1] * g(A / e[1])) + e[2] * g(I / e[2])


def fixed_weight_derivative(p, e, S, A, I):
    d = field(p, S, A, I)
    return weight(p, e, I) * ((1 - e[0] / S) * d[0] + (1 - e[1] / A) * d[1]) + (1 - e[2] / I) * d[2]


def printed_bound(p, e, S, A, I):
    mu, nu, al, dA, dI, bA, bI, c = p
    u, y, z, w = S / e[0], A / e[1], I / e[2], weight(p, e, I)
    return (-w * (u - 1) ** 2 * (mu + nu) * e[0] / u
            - w * (g(u) + g(1 / u)) * bA * e[1] * e[0] / (1 + c * g(y) * e[1])
            - w * (g(u * z / y) + g(1 / u)) * bI * e[2] * e[0] / (1 + c * g(z) * e[2]))


note = (.1, .3, .1, .1, .1, .4, .4, 1)
r = printed_r0(note)
print("R0 printed %.3f, with mu/(mu+nu) %.3f, equilibrium: %s" % (r, r * .1 / .4, equilibrium(note)))

p = (.02, .1, 1, .5, .5, 3, 5, 1)
e = equilibrium(p)
x = (.1, .8, .05)
h, d = 1e-6, field(p, *x)
slope = (lyapunov(p, e, *[a + h * b for a, b in zip(x, d)]) - lyapunov(p, e, *[a - h * b for a, b in zip(x, d)])) / (2 * h)
print("correct R0 %.3f; at (S, A, I) = %s: dV/dt = %+.3f, with the weight held fixed %+.3f"
      % (printed_r0(p) * p[0] / (p[0] + p[1]), x, slope, fixed_weight_derivative(p, e, *x)))

random.seed(1)
for q in [(.1, .3, .1, .1, .1, 2, 2), (.02, .1, 1, .5, .5, 3, 5), (.1, 0, .3, .2, .2, 1, 1.5), (.2, .1, 2, .1, .05, 1, 2)]:
    out = []
    for c in (1, 0):
        rates, bad, n = q + (c,), 0, 20000
        eq = equilibrium(rates)
        for _ in range(n):
            w = [random.expovariate(1) for _ in range(4)]
            s = [v / sum(w) for v in w[:3]]
            b = printed_bound(rates, eq, *s)
            bad += fixed_weight_derivative(rates, eq, *s) > b + 1e-9 * (1 + abs(b))
        out.append("c = %d: %.1f %%" % (c, 100 * bad / n))
    print("printed final inequality violated,", q, "|", ", ".join(out))

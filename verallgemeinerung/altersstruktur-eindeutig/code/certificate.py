"""Interval check (mpmath.iv) that Phi(J) = (1/J) int h i da is NOT decreasing for
constant g, w with g > 2w.  Independent of the program of the counterexample thread.
Model: s' = -J b s + w r, i' = J b s - g i, r' = g i - w r, s(0) = 1, no mortality before the
end of life; h = 1 in the last age stage and 0 before.  All rates are rational and piecewise constant.
"""
from fractions import Fraction as Q
from mpmath import iv

iv.dps = 60
TERMS = 45


def I(q):
    q = Q(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def step(J, b, t, g, w, h, y, de=0):
    """exp(A t) y for the augmented state (s, i, r, int h i): scaled Taylor sum + remainder."""
    lam = Q(J) * Q(b)
    A = [[-lam, 0, w, 0], [lam, -(g + de), 0, 0], [0, g, -w, 0], [0, h, 0, 0]]
    norm = max(sum(abs(Q(x)) for x in row) for row in A)
    n = int(norm * Q(t)) + 1
    dt = Q(t) / n                     # norm * dt <= 1
    Ai = [[I(Q(x) * dt) for x in row] for row in A]
    K = TERMS
    for _ in range(n):
        term, total = list(y), list(y)
        for k in range(1, K + 1):
            term = [sum((Ai[a][c] * term[c] for c in range(4)), iv.mpf(0)) / k for a in range(4)]
            total = [u + v for u, v in zip(total, term)]
        size = max(abs(v).b for v in y)
        fact = iv.mpf(1)
        for k in range(1, K + 2):
            fact *= k
        rem = (2 * iv.mpf(size) / fact).b    # sum_{k>K} 1/k! <= 2/(K+1)!
        y = [u + iv.mpf([-rem, rem]) for u in total]
    return y


def phi(J, ex):
    y = [iv.mpf(1), iv.mpf(0), iv.mpf(0), iv.mpf(0)]
    last = len(ex["b"]) - 1
    for k, (b, t) in enumerate(zip(ex["b"], ex["len"])):
        g, w, de = (ex[n][k] if isinstance(ex.get(n, 0), list) else ex.get(n, 0) for n in ("g", "w", "delta"))
        y = step(J, b, t, g, w, int(k == last), y, de)
    return y[3] / I(J)


EXAMPLES = [
    dict(name="A: g/w = 10", g=Q(1), w=Q(1, 10), b=[1, 0, 300, 0, Q(1, 2)],
         len=[1, 2, Q(1, 10), 14, Q(1, 100)], J=[Q(1, 4), Q(3)]),
    dict(name="B: g/w = 4", g=Q(1), w=Q(1, 4), b=[1, 0, 40, 0, Q(1, 100)],
         len=[1, 2, Q(1, 2), 20, Q(1, 10)], J=[Q(1, 2), Q(1)]),
    dict(name="C: g/w = 100 (example of the counterexample thread)", g=Q(1), w=Q(1, 100),
         b=[Q(1, 100), 100, 0, Q(1, 1000)], len=[20, Q(1, 10), 12, 1], J=[Q(5), Q(20)],
         prec=(300, 170)),
    dict(name="D: g + delta <= 2w at every age, but disease deaths delta(a) in stage 3 only",
         g=[Q(2), Q(0), Q(0), Q(1)], w=[Q(1)] * 4, delta=[Q(0), Q(0), Q(2), Q(0)],
         b=[Q(1, 10), 200, 0, Q(1, 10)], len=[1, Q(1, 20), 6, 1], J=[Q(1), Q(4)], prec=(150, 100)),
]

if __name__ == "__main__":
    for ex in EXAMPLES:
        iv.dps, TERMS = ex.get("prec", (60, 45))
        lo, hi = (phi(J, ex) for J in ex["J"])
        ratio = hi / lo
        print(ex["name"], " J =", *map(str, ex["J"]))
        print("   ratio Phi(J2)/Phi(J1) in", iv.nstr(ratio, 15), " rises:", bool(ratio.a > 1))

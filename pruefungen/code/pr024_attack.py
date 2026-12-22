"""Search for V' >= 0 and for V <= V(e) with 160 digits, V' straight from the model.
Rates over 12 orders of magnitude, states down to 1e-30 from every face, near the equilibrium,
W_ii = 0, one-way rings. Planted mistakes must be found by the same search."""
import random
import sys
from fractions import Fraction as Q

from mpmath import mp, mpf, log

from pr024_common import balance_weights, rates, terms, value

mp.dps = 160
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
NETS = 400


def spread(e):
    return Q(10) ** rng.randint(-e, e) * Q(rng.randint(1, 999), 100)


def simplex(e):
    p = [spread(e) for _ in range(3)]
    return [q / sum(p) for q in p]


def net():
    n = rng.randint(1, 6)
    kind = rng.choice(["full", "sparse", "zero diagonal", "one-way ring"]) if n > 1 else "full"
    W = [[Q(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            ring = j == (i + 1) % n
            more = kind == "full" or (kind != "one-way ring" and i != j and rng.random() < .4) \
                or (kind == "sparse" and i == j and rng.random() < .5)
            if ring or more:
                W[i][j] = spread(3)
    e = rng.choice([0, 1, 3])
    return W, *map(list, zip(*[simplex(e) for _ in range(n)]))


def states(xs, ys, zs):
    n = len(xs)
    for e in (0, 0, 1, 3, 10, 30):
        yield [simplex(e) for _ in range(n)]
    for k in range(3):                       # all cities close to the same corner
        yield [[Q(1) - 2 * Q(1, 10**20) if m == k else Q(1, 10**20) for m in range(3)] for _ in range(n)]
    for h in (Q(1, 10**3), Q(1, 10**12)):    # close to the equilibrium
        m = min(xs + ys + zs)
        out = []
        for i in range(n):
            a, b = (Q(rng.randint(-99, 99), 300) * h * m for _ in range(2))
            out.append([xs[i] + a, ys[i] - a - b, zs[i] + b])
        yield out
    yield [[xs[i], ys[i], zs[i]] if i else simplex(1) for i in range(n)]   # only one city is off
    t = Q(1, 10**15)                         # x = x*, only y and z exchanged
    yield [[xs[i], (1 - xs[i]) * t, (1 - xs[i]) * (1 - t)] for i in range(n)]


def run(control=None):
    count = up = low = apart = 0
    for _ in range(NETS):
        W, xs, ys, zs = net()
        c = balance_weights(W, xs, ys)
        assert all(q > 0 for q in c)
        if control == "c = 1":
            c = [Q(1)] * len(xs)
        f = lambda v: [mpf(q.numerator) / q.denominator for q in v]
        Wm, c_, X, Y, Z = [f(r) for r in W], f(c), f(xs), f(ys), f(zs)
        k = max(c_)
        c_ = [q / k for q in c_]
        for st in states(xs, ys, zs):
            if all(tuple(st[i]) == (xs[i], ys[i], zs[i]) for i in range(len(xs))):
                continue
            x, y, z = map(f, zip(*st))
            ls, lu, lv = ([log(p / q) for p, q in zip(a, b)] for a, b in ((x, X), (z, Z), (y, Y)))
            d, r = terms(Wm, X, Y, Z, c_, x, z, ls, lu, lv, control)
            count += 1
            up += d >= 0
            low += value(X, Y, Z, c_, x, y, z, log) <= 0
            apart += abs(d - r) > mpf(10) ** -30 * (abs(d) + abs(r))
    print(f"{control or 'as claimed'}: {count} states, V' >= 0 at {up}, V <= V(e) at {low}, "
          f"formula differs at {apart}", flush=True)


def derivative_check():
    """V' of `terms` against a difference quotient of V itself along the vector field."""
    worst = mpf(0)
    for _ in range(100):
        W, xs, ys, zs = net()
        n = len(xs)
        f = lambda v: [mpf(q.numerator) / q.denominator for q in v]
        c = f(balance_weights(W, xs, ys))
        Wm, X, Y, Z = [f(r) for r in W], f(xs), f(ys), f(zs)
        x, y, z = map(f, zip(*[simplex(1) for _ in range(n)]))
        g, d = rates(Wm, X, Y, Z)
        dy = [x[i] * sum(Wm[i][j] * y[j] for j in range(n)) - g[i] * y[i] for i in range(n)]
        dz = [g[i] * y[i] - d[i] * z[i] for i in range(n)]
        h = mpf(10) ** -30 / (1 + max(map(abs, dy + dz)))
        V = lambda t: value(X, Y, Z, c, [x[i] - t * (dy[i] + dz[i]) for i in range(n)],
                            [y[i] + t * dy[i] for i in range(n)], [z[i] + t * dz[i] for i in range(n)], log)
        logs = ([log(p / q) for p, q in zip(a, b)] for a, b in ((x, X), (z, Z), (y, Y)))
        exact = terms(Wm, X, Y, Z, c, x, z, *logs)[0]
        worst = max(worst, abs((V(h) - V(-h)) / (2 * h) / exact - 1))
    print("V' against a difference quotient of V, worst relative error:", mp.nstr(worst, 3))


derivative_check()
for control in ("c = 1", "V: weight z* instead of y*", "V: square in x", "formula: 1-x* instead of 1-x", None):
    run(control)

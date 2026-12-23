"""Exact proofs of the polynomial inequalities used in SATZ.md (rational arithmetic only).

Method: a polynomial on a box is positive if all its Bernstein coefficients are >= 0 and not
all are 0 ("nonneg" below).  A box on which that fails is halved.  A box is skipped only if a
listed side condition is violated on the whole box (again by Bernstein coefficients).
A claim is a list of alternatives; each alternative is a list of polynomials that must all be
nonnegative on the box.  The program ends with an error if a claim cannot be proved.
"""
import sys
from fractions import Fraction as Fr
from math import comb

import sympy as sp


def coeffs(poly, xs):
    p = sp.Poly(sp.expand(poly), *xs)
    deg = [p.degree(x) for x in xs]
    return deg, {m: Fr(int(c.p), int(c.q)) for m, c in p.terms()}


def bernstein(deg, cf, box):
    """Bernstein coefficients on the box, as dict index -> value."""
    cur = dict(cf)
    for i, (lo, hi) in enumerate(box):
        n, w = deg[i], hi - lo
        # power basis in x -> power basis in t, x = lo + w t
        new = {}
        for m, c in cur.items():
            for k in range(m[i] + 1):
                key = m[:i] + (k,) + m[i + 1:]
                new[key] = new.get(key, 0) + c * comb(m[i], k) * lo ** (m[i] - k) * w ** k
        # power basis in t -> Bernstein basis
        cur = {}
        for m, c in new.items():
            if c == 0:
                continue
            for j in range(m[i], n + 1):
                key = m[:i] + (j,) + m[i + 1:]
                cur[key] = cur.get(key, 0) + c * Fr(comb(j, m[i]), comb(n, m[i]))
    return cur


def nonneg(p, box):
    v = bernstein(*p, box).values()
    return all(x >= 0 for x in v)


def negative(p, box):
    """p < 0 on the whole box."""
    deg, cf = p
    b = bernstein(deg, cf, box)
    n = 1
    for d in deg:
        n *= d + 1
    return len([1 for x in b.values() if x < 0]) == n


def prove(name, xs, box, alternatives, side=(), maxdepth=40, maxboxes=60000):
    alt = [[coeffs(p, xs) for p in a] for a in alternatives]
    sd = [coeffs(p, xs) for p in side]
    stack = [([(Fr(a), Fr(b)) for a, b in box], 0)]
    width = [Fr(b) - Fr(a) for a, b in box]
    done = 0
    while stack:
        b, d = stack.pop()
        done += 1
        if done > maxboxes:
            return name, False, done, [tuple(map(float, x)) for x in b]
        if any(negative(s, b) for s in sd):
            continue
        if any(all(nonneg(p, b) for p in a) for a in alt):
            continue
        if d >= maxdepth:
            return name, False, done, [tuple(map(float, x)) for x in b]
        i = max(range(len(b)), key=lambda k: (b[k][1] - b[k][0]) / width[k])
        lo, hi = b[i]
        mid = (lo + hi) / 2
        stack.append((b[:i] + [(lo, mid)] + b[i + 1:], d + 1))
        stack.append((b[:i] + [(mid, hi)] + b[i + 1:], d + 1))
    return name, True, done, None


R = sp.Rational
w, g, d, h, e, t, y = sp.symbols("w g d h e t y")


def num(expr, positive_denominator):
    """Numerator of expr; the denominator must be the given positive expression up to a factor > 0."""
    n = sp.cancel(sp.together(expr * positive_denominator))
    assert sp.denom(n).is_number and sp.denom(n) > 0, sp.denom(n)
    return sp.expand(sp.numer(n))


def claims():
    out = {}
    # ---- kappa < nu < 1, disc function.  w = 1/P, d = beta - 1, s = g^2, R0 = 1 + P
    s = g ** 2
    D = 1 - d * w                                   # (P - d)/P
    Phi = (2 * g + 1) / (g + 1) ** 2
    # margin 1/1000: makes the inequalities strict for s > 0, s != 1
    C2 = (1 - d) * w * s / 2 + R(999, 1000) * s * Phi - (1 + w) * D / 4 - (1 + d) ** 2 * s ** 2 * w ** 2 / (4 * (1 + w) * D)
    C2n = num(C2, 4 * (1 + w) * D * (g + 1) ** 2)
    LamSum = (2 + w * (1 - s) * (1 - d)) / ((1 + w) * D)
    c = 1 - s - s * LamSum
    A = 1 + w * (1 - s)
    LamAB = (1 - s * w / (1 + w)) * (1 + d * s * w / D)
    Gc = c * A + LamAB - (1 - s) - (1 - g) ** 2 - s / 1000
    cn, Gn = num(c, (1 + w) * D), num(Gc, (1 + w) * D)
    side = [R(5, 13) - d * w]                       # P >= 2.6 d
    out["disc, s<=1"] = ([w, g, d], [(0, 1), (0, 1), (0, R(1, 2))], [[C2n], [cn, Gn]], side)
    # s >= 1: h = 1/g, y = s/R0 in (0,1], hence w = y h^2/(1 - y h^2); w <= 1 <=> 2 y h^2 <= 1
    W = y * h ** 2 / (1 - y * h ** 2)
    C2h = C2.subs(g, 1 / h).subs(w, W)
    C2hn = num(C2h * h, 4 * (1 + h) ** 2 * (1 - (1 + d) * y * h ** 2) * (1 - y * h ** 2) ** 2)
    side1 = [R(5, 13) * (1 - y * h ** 2) - d * y * h ** 2, 1 - 2 * y * h ** 2]
    out["disc, s>=1"] = ([h, y, d], [(0, 1), (0, 1), (0, R(1, 2))], [[C2hn]], side1)
    # ---- bound of d by T.  e = B/(m-B) in (0,1/3], t = (1+delta)/(m-B+1+delta)
    q = (1 + e) * t * (1 - t)
    first = R(5, 13) * (1 - q) - q
    full = num(R(5, 13) + R(35, 52) * e * (1 - e * (1 - t) / t) - q / (1 - q), t * (1 - q))
    out["d <= 5/13 + 35/(52 T)"] = ([e, t], [(0, R(1, 3)), (0, 1)], [[first], [full]], [t - e * (1 - t)])
    # ---- corner, small R0: x = w in (0,1], e, t in [0,1], v = 1 + (5/2) t x
    x = w
    v = 1 + R(5, 2) * t * x
    F = v * (1 - x) / e + e / v - 2 + x - t * x * (1 - e) + v * x ** 2 + 22 * (1 - t) ** 2 * x ** 2 - x ** 2 / 1000
    # F_t vanishes to second order at x = 0, e = 1: two charts
    k = y
    Fa = num(F.subs(e, 1 - k * x) / x ** 2, (1 - k * x) * v)
    Fb = num(F.subs(x, k * (1 - e)) / (1 - e) ** 2, e * v.subs(x, k * (1 - e)))
    out["corner F_t, 1-e <= x"] = ([x, k, t], [(0, 1)] * 3, [[Fa]], [])
    out["corner F_t, x <= 1-e"] = ([e, k, t], [(0, 1)] * 3, [[Fb]], [])
    F1 = F.subs(t, 1) - R(13, 1000) * (1 - e) ** 2
    out["corner F_1 with loss"] = ([x, e], [(0, 1), (0, 1)], [[num(F1, e * v.subs(t, 1))]], [])
    # ---- controls: false claims (must fail)
    side_bad = [R(1, 2) * (1 - y * h ** 2) - d * y * h ** 2, 1 - 2 * y * h ** 2]     # P >= 2 d only
    out["control, P >= 2d"] = ([h, y, d], [(0, 1), (0, 1), (0, R(1, 2))], [[C2hn]], side_bad)
    out["control, only c>=0 branch"] = ([w, g, d], [(0, 1), (0, 1), (0, R(1, 2))], [[cn, Gn]], side)
    return out


if __name__ == "__main__":
    cl = claims()
    names = list(cl) if len(sys.argv) < 2 else [list(cl)[int(sys.argv[1])]]
    bad = 0
    for n in names:
        xs, box, alt, side = cl[n]
        ctrl = n.startswith("control")
        name, ok, boxes, where = prove(n, xs, box, alt, side, maxboxes=3000 if ctrl else 60000)
        print(f"{name:32s} {'proved' if ok else 'NOT proved'}  boxes {boxes}" + (f"  stuck at {where}" if where else ""), flush=True)
        bad += (ok == ctrl)
    sys.exit(bad)

"""Check of PR 52, section 7: examples A, B, C with integers and fractions only (no sympy, own Sturm chain)."""
from fractions import Fraction as Q


def ev(p, x):
    r = Q(0)
    for a in reversed(p):
        r = r * x + a
    return r


def der(p): return [i * a for i, a in enumerate(p)][1:]


def mul(p, q):
    r = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def add(p, q, f=1):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Q(0)) + f * (q[i] if i < len(q) else Q(0)) for i in range(n)]


def trim(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def roots(p, a, b):
    """number of distinct real roots in (a, b], Sturm"""
    ch = [trim(p), trim(der(p))]
    while ch[-1]:
        u, v = list(ch[-2]), ch[-1]
        while len(u) >= len(v):
            f = u[-1] / v[-1]
            for i in range(len(v)):
                u[len(u) - len(v) + i] -= f * v[i]
            u = u[:-1]
        ch.append([-t for t in trim(u)])
    ch.pop()

    def var(x):
        s = [t for t in (ev(q, x) for q in ch) if t != 0]
        return sum(s[i] * s[i + 1] < 0 for i in range(len(s) - 1))
    return var(a) - var(b)


assert roots([Q(-6), Q(11), Q(-6), Q(1)], Q(0), Q(5)) == 3 and roots([Q(1), Q(0), Q(1)], Q(-9), Q(9)) == 0   # control


def city(num, den, W, ga, de, y0):
    """x' = de z - x W g, y' = x W g - ga y, in coordinates (y, z); g = num/den.  Returns residual, trace, det, e"""
    T = 1 + ga / de
    g = ev(num, y0) / ev(den, y0)
    gp = (ev(der(num), y0) * ev(den, y0) - ev(num, y0) * ev(der(den) or [Q(0)], y0)) / ev(den, y0) ** 2
    x = 1 - T * y0
    a11, a12, a21, a22 = x * W * gp - W * g - ga, -W * g, ga, -de
    return x * W * g - ga * y0, a11 + a22, a11 * a22 - a12 * a21, y0 * gp / g, (x, g, gp)


def endemic(num, den, W, ga, de):
    """(1 - T y) W num/y - ga den = 0 on (0, 1/T)"""
    T = 1 + ga / de
    assert num[0] == 0
    p = add([W * t for t in mul([Q(1), -T], num[1:])], den, -ga)
    assert ev(p, 1 / T) != 0
    return roots(p, Q(0), 1 / T)


one = [Q(1)]
print("A")
num, ga, de = [Q(0), Q(1), Q(143, 614), Q(1210, 307)], Q(1, 10), Q(1)
W = ga * Q(1, 10) / ((1 - Q(11, 10) * Q(1, 10)) * ev(num, Q(1, 10)))
print("  W", W, " R0 = W g'(0)/gamma =", W / ga, float(W / ga), " endemic equilibria:", endemic(num, one, W, ga, de),
      " g' > 0 on [0,1]:", roots(der(num), Q(-1, 10 ** 6), Q(1)) == 0 and ev(der(num), Q(0)) > 0)
for y0 in (Q(1, 10), Q(1, 4), Q(1, 2)):
    res, tr, dt, e, _ = city(num, one, W, ga, de, y0)
    print("  y* =", y0, " residual", res, " trace < 0:", tr < 0, " det sign:", (dt > 0) - (dt < 0), " e =", e, " 1/(1-y*) =", 1 / (1 - y0))
print("B")
num, ga, de = [Q(0), Q(1, 104), Q(0), Q(1)], Q(1), Q(1, 10)
W, y0 = Q(8788, 21), Q(1, 13)
res, tr, dt, e, _ = city(num, one, W, ga, de, y0)
print("  R0 =", W / 104, float(W / 104), " endemic equilibria:", endemic(num, one, W, ga, de), " residual", res, " trace", tr, " det", dt)
print("C")
num, den, ga, de, y0 = [Q(0), Q(1)], [Q(1), Q(0), Q(0), Q(0), Q(144)], Q(1, 10), Q(1), Q(1, 2)
W = Q(20, 9)
res, tr, dt, e, (x, g, gp) = city(num, den, W, ga, de, y0)
# antisymmetric perturbation of two cities infected only by each other: the x W g' term changes sign
a11 = -x * W * gp - W * g - ga
print("  R0 =", W / ga, " residual", res, " e =", e, " one city: trace", tr, "det", dt, " antisymmetric block: det", a11 * -de + W * g * ga)
# (C): d/dy (1-y)/(1+144 y^4) < 0  <=>  -(1+144y^4) - (1-y) 576 y^3 < 0, all terms negative on (0,1)
p = add([-t for t in den], mul([Q(1), Q(-1)], [Q(0), Q(0), Q(0), Q(576)]), -1)
print("  (C) holds on (0,1]:", roots(p, Q(0), Q(1)) == 0 and ev(p, Q(1, 2)) < 0, "  endemic equilibria of one city:", endemic(num, den, W, ga, de))

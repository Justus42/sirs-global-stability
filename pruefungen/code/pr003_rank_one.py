"""Review of PR 3, section 3 item 3 and Proposition 2 of arXiv 2604.21065:
own check for two cities, W = a b^T, equal gamma (exact rationals).
(1) V' of the Gatti-Como function equals the printed formula and is negative;
(2) the separate-logarithm weights a = c/x*, b = c delta/(x* gamma) give V' > 0
    at z = z*, y -> 0 in the same systems."""
import random
from fractions import Fraction as Q

rnd = random.Random(77)
n, N = 2, 500
eq = neg = tot = sep = strict = 0
for _ in range(N):
    q = lambda: Q(rnd.randint(1, 99), rnd.randint(1, 99))
    a, d, g = [q(), q()], [q(), q()], q()
    h = q()  # prescribe h* = b.y*, then x_i* = 1/(1 + a_i h (1/g + 1/d_i))
    xs = [1 / (1 + a[i] * h * (1 / g + 1 / d[i])) for i in range(n)]
    ys = [xs[i] * a[i] * h / g for i in range(n)]
    zs = [g * ys[i] / d[i] for i in range(n)]
    t = Q(rnd.randint(1, 99), 100)
    b = [t * h / ys[0], (1 - t) * h / ys[1]]
    assert sum(b[i] * ys[i] for i in range(n)) == h
    assert all(xs[i] + ys[i] + zs[i] == 1 for i in range(n))
    for _ in range(20):
        p = [[rnd.randint(1, 999) for _ in range(3)] for _ in range(n)]
        x, y, z = ([Q(p[i][k], sum(p[i])) for i in range(n)] for k in range(3))
        H = sum(b[i] * y[i] for i in range(n))
        dx = [d[i] * z[i] - x[i] * a[i] * H for i in range(n)]
        dy = [x[i] * a[i] * H - g * y[i] for i in range(n)]
        dz = [g * y[i] - d[i] * z[i] for i in range(n)]
        lhs = sum(b[i] / xs[i] * (x[i] - xs[i]) * dx[i]
                  + d[i] * b[i] / (g * xs[i]) * (z[i] - zs[i]) * dz[i] for i in range(n))
        lhs += (1 - h / H) * sum(b[i] * dy[i] for i in range(n))
        rhs = -sum(a[i] * b[i] * H / xs[i] * (x[i] - xs[i]) ** 2
                   + d[i] * b[i] * (g + d[i]) / (g * xs[i]) * (z[i] - zs[i]) ** 2 for i in range(n))
        tot += 1
        eq += lhs == rhs
        neg += lhs < 0
    # separate logarithms: sign of V' at z = z* for y -> 0 (exact limit): positive iff s1 != s2
    s = [1 + ys[i] / xs[i] for i in range(n)]
    sep += s[0] != s[1]
print(f"formula exact: {eq}/{tot}, V' < 0: {neg}/{tot}")
print(f"separate logarithms: V' > 0 near y = 0 in {sep}/{N} systems")

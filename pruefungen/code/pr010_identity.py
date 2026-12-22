"""Check of pull request 10: identity (1) of SATZ.md against V differentiated by sympy."""
import random

import sympy as sp

R = range(2)
W = sp.Matrix(2, 2, sp.symbols("W11 W12 W21 W22"))
xs, ys, mu = sp.symbols("xs1 xs2"), sp.symbols("ys1 ys2"), sp.symbols("mu1 mu2")
y, z = sp.symbols("y1 y2"), sp.symbols("z1 z2")
zs = [1 - xs[i] - ys[i] for i in R]
I = [W[i, 0] * ys[0] + W[i, 1] * ys[1] for i in R]
g = [xs[i] * I[i] / ys[i] for i in R]
d = [g[i] * ys[i] / zs[i] for i in R]
N = xs[1] * W[1, 0] * ys[0] ** 2 + xs[0] * W[0, 1] * ys[1] ** 2
p = [xs[1] * W[1, 0] * ys[0] / N, xs[0] * W[0, 1] * ys[1] / N]
lam = [1 - c for c in mu]
x = [1 - y[i] - z[i] for i in R]
h = p[0] * y[0] + p[1] * y[1]

V = sum(lam[i] * p[i] / (2 * xs[i]) * ((x[i] - xs[i]) ** 2 + d[i] / g[i] * (z[i] - zs[i]) ** 2)
        for i in R) + h - 1 - sp.log(h)
inf = [W[i, 0] * y[0] + W[i, 1] * y[1] for i in R]
left = sum(sp.diff(V, y[i]) * (x[i] * inf[i] - g[i] * y[i]) + sp.diff(V, z[i]) * (g[i] * y[i] - d[i] * z[i])
           for i in R)

m = [W[i, 0] / p[0] - W[i, 1] / p[1] for i in R]
A = [lam[i] / (p[i] * xs[i]) for i in R]
K = [A[i] * d[i] * (g[i] + d[i]) / g[i] for i in R]
a, c = [p[i] * (x[i] - xs[i]) for i in R], [p[i] * (z[i] - zs[i]) for i in R]
G, w = 1 - h, p[0] * y[0] / h - p[0] * ys[0]
right = -sum(A[i] * inf[i] * a[i] ** 2 + K[i] * c[i] ** 2 + G * (mu[i] * I[i] + w * m[i]) * a[i]
             + h * w * lam[i] * m[i] * a[i] for i in R)

names = [*W, *xs, *ys, *mu, *y, *z]
rnd = random.Random(5)


def rate():
    return sp.Rational(rnd.randint(1, 60), rnd.randint(1, 60))


def fractions3():
    u = [rate() for _ in range(3)]
    return [v / sum(u) for v in u]


good = 0
for t in range(300):
    e, s = [fractions3(), fractions3()], [fractions3(), fractions3()]
    yy, rates = [s[0][1], s[1][1]], [rate() for _ in range(4)]
    if t % 3 == 0:
        yy[t % 2] = sp.Integer(0)  # one city exactly at y = 0
    if t % 5 == 0:
        yy = [v / 10 ** 9 for v in yy]
    if t % 7 == 0:
        rates[0] = sp.Integer(0)
    at = dict(zip(names, [*rates, e[0][0], e[1][0], e[0][1], e[1][1], rate() / 70, rate() / 70, *yy,
                          s[0][2], s[1][2]]))
    diff = left.xreplace(at) - right.xreplace(at)
    assert diff.is_Rational
    good += diff == 0
print(f"identity (1): exact at {good} of 300 points, 100 of them with one city at y = 0")

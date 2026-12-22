"""Exact examples (rational numbers only) of what happens without the conditions on g.  mu = 0, delta = 1 unless stated.
Model of one city: x' = delta z - x W g(y),  y' = x W g(y) - gamma y,  z' = gamma y - delta z."""
from sympy import Rational as Q, symbols, Poly, Matrix, eye, simplify, diff, solve, together, fraction, real_roots
y, L, a, b, k = symbols("y L a b k")


def jac(g, W, ga, de, y0):
    """Jacobian in (y, z) at the equilibrium with y = y0"""
    x0 = 1 - y0 * (1 + ga / de); F, F1 = W * g.subs(y, y0), W * diff(g, y).subs(y, y0)
    assert simplify(x0 * F - ga * y0) == 0 and x0 > 0
    return Matrix([[x0 * F1 - ga - F, -F], [ga, -de]])


def n_endemic(g, W, ga, de):
    """number of equilibria with 0 < y < 1/T, T = 1 + ga/de (exact root count)"""
    T = 1 + ga / de
    num = Poly(fraction(together((1 - T * y) * W * simplify(g / y) - ga))[0], y)
    return num.count_roots(0, 1 / T), num


print("A. One city, R0 > 1, three endemic equilibria")
ga, de = Q(1, 10), Q(1); T = 1 + ga / de; r = [Q(1, 10), Q(1, 4), Q(1, 2)]
s = solve([1 + a * t + b * t**2 - k / (1 - T * t) for t in r], [a, b, k])
g = y * (1 + s[a] * y + s[b] * y**2); W = ga / s[k]
c, num = n_endemic(g, W, ga, de)
q = Poly(diff(g, y), y)
print("  gamma = 1/10, delta = 1, W =", W, ", g =", g, ", R0 =", 1 / s[k], "=", float(1 / s[k]))
print("  g increasing on [0,1]:", q.count_roots(0, 1) == 0 and q.eval(0) > 0, "; number of endemic equilibria:", c)
assert c == 3 and 1 / s[k] > 1 and q.count_roots(0, 1) == 0
for t in r:
    J = jac(g, W, ga, de, t); e = t * diff(g, y).subs(y, t) / g.subs(y, t)
    kind = "saddle" if J.det() < 0 else ("stable" if J.trace() < 0 else "unstable")
    print(f"  y* = {t}: slope number e = {float(e):.3f}, 1/(1-y*) = {float(1/(1-t)):.3f}, det {float(J.det()):+.4f}, trace {float(J.trace()):+.4f}: {kind}")
    assert kind == ("saddle" if t == r[1] else "stable")

print("B. One city, R0 > 1, exactly one endemic equilibrium, and it repels (so solutions oscillate)")
found = None
for dd in (Q(1, 10), Q(1, 5), Q(3, 10)):
    for f in (Q(1, 2), Q(3, 4), Q(1)):
        y0 = 1 / (1 + 1 / dd + 1 / f)
        for m in range(2, 400, 3):
            ep = Q(1, m) * y0; g = y**3 + ep * y; W = f / g.subs(y, y0)
            if found or W * ep <= 1: continue
            J = jac(g, W, Q(1), dd, y0)
            if J.trace() > 0 and J.det() > 0 and n_endemic(g, W, Q(1), dd)[0] == 1: found = (dd, g, W, y0, W * ep, J)
dd, g, W, y0, R0, J = found
print(f"  gamma = 1, delta = {dd}, g = {g}, W = {W}, R0 = {R0} = {float(R0):.4f}, y* = {y0}, trace {J.trace()} > 0, det {J.det()} > 0")

print("C. Two equal cities, each infected only by the other, g = y/(1 + 144 y^4) (falls for large y)")
g = y / (1 + 144 * y**4); ga, de, y0 = Q(1, 10), Q(1), Q(1, 2); x0 = 1 - y0 * (1 + ga / de); W = ga * y0 / (x0 * g.subs(y, y0))
e = simplify(y0 * diff(g, y).subs(y, y0) / g.subs(y, y0)); f = W * g.subs(y, y0); F1 = W * diff(g, y).subs(y, y0)
own = Matrix([[-ga - f, -f], [ga, -de]]); oth = Matrix([[x0 * F1, 0], [0, 0]])
print(f"  gamma = 1/10, delta = 1, W = {W}, R0 = {W/ga} = {float(W/ga):.2f}, y* = 1/2 in both, slope number e = {e}, -1/(1-y*) = {-1/(1-y0)}")
S, D = own + oth, own - oth
print("  one city alone with this W: trace", S.trace(), " det", S.det(), "-> stable;  difference of the two cities: det", D.det(), "-> unstable")
assert S.det() > 0 and S.trace() < 0 and D.det() < 0 and W / ga > 1
q = Poly(fraction(together(diff((1 - y) * g / y, y)))[0], y)
print("  (1-y) g(y)/y decreasing on (0,1):", all(q.eval(Q(i, 97)) < 0 for i in range(1, 97)) and q.count_roots(Q(1, 1000), Q(999, 1000)) == 0)

"""Equilibria, slopes and R0 with error bounds (Arb balls)."""
from flint import arb, ctx

ctx.prec = 200
C0, C, K = arb(1) / 40, arb(4), 400
EPS = arb(-8).exp()


def G(J):
    u, e = (-J).exp(), (-K * J).exp()
    P = EPS + u * (1 - EPS - e)
    s = (1 - EPS) ** 2 - u * ((1 - EPS) ** 2 - e)
    return C0 * P + C * (EPS * P + s * (1 - u))


def dG(J):
    u, e = (-J).exp(), (-K * J).exp()
    dP = -u * (1 - EPS - e) + K * u * e
    P = EPS + u * (1 - EPS - e)
    s = (1 - EPS) ** 2 - u * ((1 - EPS) ** 2 - e)
    ds = u * ((1 - EPS) ** 2 - e) - K * u * e
    return C0 * dP + C * (EPS * dP + ds * (1 - u) + s * u)


def root(lo, hi):
    a, b = arb(lo), arb(hi)
    up = bool(G(b) - b > 0)
    assert (G(a) - a < 0) if up else (G(a) - a > 0)
    for _ in range(130):
        m = ((a + b) / 2).mid()
        v = G(m) - m
        if v > 0:
            a, b = (a, m) if up else (m, b)
        elif v < 0:
            a, b = (m, b) if up else (a, m)
        else:
            break
    return a.union(b)


for name, lo, hi in (("low", "0.02", "0.05"), ("middle", "0.2", "1.8"), ("high", "3", "5")):
    J = root(lo, hi)
    print(f"{name:6s} J = {J.str(25)}   G'(J) = {dG(J).str(12)}")
print("R0 =", (C0 * (EPS + K) + C * (EPS * (EPS + K) + 1)).str(12))

"""Rigorous evaluation of the cohort integral of the age-structured SIRS model.

Rates are piecewise constant in age.  For a constant force J the cohort solves
    s' = -(J b + mu) s + w r,   i' = J b s - (g + mu) i,   r' = g i - (w + mu) r,
s(0) = 1, i(0) = r(0) = 0 (survival is included), and
    F(J) = int h i da.
All numbers are Arb balls (python-flint), so every printed sign is proved.
"""
from flint import arb, arb_mat, ctx, fmpq

ctx.prec = 200


def q(x):
    """Exact rational from an int, a fraction string or a decimal string."""
    if isinstance(x, fmpq):
        return x
    if isinstance(x, int):
        return fmpq(x)
    if "/" in x:
        n, d = x.split("/")
        return fmpq(int(n), int(d))
    neg = x.startswith("-")
    x = x.lstrip("-")
    e = 0
    if "e" in x:
        x, ex = x.split("e")
        e = int(ex)
    if "." in x:
        a, b = x.split(".")
        n, d = int((a or "0") + b), 10 ** len(b)
    else:
        n, d = int(x), 1
    v = fmpq(n, d) * (fmpq(10) ** e if e >= 0 else fmpq(1, 10 ** (-e)))
    return -v if neg else v


class Cohort:
    """stages: list of (length, b, g, w, h); length None = up to infinite age."""

    def __init__(self, stages, mu):
        self.stages = [tuple(None if y is None else q(y) for y in st) for st in stages]
        self.mu = q(mu)

    def matrix(self, J, st):
        _, b, g, w, h = st
        m = self.mu
        return [[-J * b - m, fmpq(0), w], [J * b, -g - m, fmpq(0)], [fmpq(0), g, -w - m]], h

    def F(self, J):
        """Ball containing int h i da, for an exact rational J."""
        J = q(J)
        v = arb_mat(4, 1, [1, 0, 0, 0])
        for st in self.stages:
            A, h = self.matrix(J, st)
            if st[0] is None:
                M = arb_mat(3, 3, [arb(-x) for row in A for x in row])
                x = M.solve(arb_mat(3, 1, [v[0, 0], v[1, 0], v[2, 0]]))
                return v[3, 0] + arb(h) * x[1, 0]
            rows = [arb(x * st[0]) for row in A for x in row + [fmpq(0)]]
            rows += [arb(0), arb(h * st[0]), arb(0), arb(0)]
            v = arb_mat(4, 4, rows).exp() * v
        return v[3, 0]

    def F0prime(self):
        """Ball containing F'(0) = lim F(J)/J (linear in the infected)."""
        s, i, f = arb(1), arb(0), arb(0)
        for st in self.stages:
            L, b, g, w, h = st
            m = self.mu
            # s' = -m s,  i' = b s - (g+m) i,  f' = h i
            if L is None:
                M = arb_mat(2, 2, [arb(m), arb(0), arb(-b), arb(g + m)])
                x = M.solve(arb_mat(2, 1, [s, i]))
                return f + arb(h) * x[1, 0]
            E = arb_mat(3, 3, [arb(x * L) for x in
                               (-m, fmpq(0), fmpq(0), b, -g - m, fmpq(0), fmpq(0), h, fmpq(0))]).exp()
            x = E * arb_mat(3, 1, [s, i, f])
            s, i, f = x[0, 0], x[1, 0], x[2, 0]
        return f


def bisect(G, lo, hi, steps=60):
    """Shrink [lo, hi] with proved opposite signs; returns exact rationals."""
    lo, hi = q(lo), q(hi)
    a = G(lo)
    b = G(hi)
    assert (a > 0 and b < 0) or (a < 0 and b > 0), (a, b)
    up = bool(b > 0)
    for _ in range(steps):
        mid = (lo + hi) / 2
        c = G(mid)
        if c > 0:
            lo, hi = (lo, mid) if up else (mid, hi)
        elif c < 0:
            lo, hi = (mid, hi) if up else (lo, mid)
        else:
            break
    return lo, hi

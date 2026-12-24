"""Three stages with births, one city, exact fractions: beta = 152, gamma = 133, delta = (1, 1, 1), birth rate mu."""
from fractions import Fraction as Q

import sympy as sp


def charpoly(beta, g, mu, d):
    r = g + mu
    ratios = [Q(1), g / (d[0] + mu)]
    for k in (1, 2):
        ratios.append(ratios[-1] * d[k - 1] / (d[k] + mu))
    x = r / beta
    y = (1 - x) / sum(ratios)
    f = beta * y
    R = lambda q: sp.Rational(q.numerator, q.denominator)
    J = sp.Matrix(4, 4, lambda i, j: 0)
    J[0, 0] = R(-f)                                       # beta x - r = 0
    for k in (1, 2, 3):
        J[0, k] = R(-f)
        J[k, k] = R(-(d[k - 1] + mu))
        J[k, k - 1] = R(g if k == 1 else d[k - 2])
    lam = sp.Symbol("lam")
    return J.charpoly(lam).all_coeffs()


def right_half_plane(c):
    """Number of roots with positive real part (Routh, no zero pivot)."""
    c = [sp.Rational(v) for v in c]
    rows = [c[0::2], c[1::2] + [0] * (len(c[0::2]) - len(c[1::2]))]
    while len(rows) < len(c):
        a, b = rows[-2], rows[-1]
        assert b[0] != 0
        rows.append([(b[0] * a[i + 1] - a[0] * b[i + 1]) / b[0] if i + 1 < len(a) else sp.Integer(0) for i in range(len(a))])
    col = [r[0] for r in rows]
    return sum(1 for p, q in zip(col, col[1:]) if p * q < 0)


if __name__ == "__main__":
    for mu in (Q(0), Q(1, 10000), Q(1, 1000), Q(1, 100), Q(1, 10)):
        c = charpoly(Q(152), Q(133), mu, (Q(1),) * 3)
        print(f"mu = {mu}: coefficients positive {all(v > 0 for v in c)}, roots with positive real part {right_half_plane(c)}")
    # the border for three equal stages (SATZ.md, section 6): a = 1 + mu, S = a^2 + w^2
    a, S, w = sp.symbols("a S w", positive=True)
    q = 1 / (a + sp.I * w)
    real = sp.simplify(sp.re(sp.expand_complex(q + q**2 + q**3)) * (a**2 + w**2) ** 3)
    poly = (a - 1) * S**2 + (2 * a**2 - 3 * a) * S + 4 * a**3
    print("Re of the kernel:", sp.simplify(real - poly.subs(S, a**2 + w**2)))
    print("border mu/delta:", [v for v in sp.solve(-12 * a**2 + 4 * a + 9, a)], float((2 * sp.sqrt(7) - 5) / 6))
    for mu, g in ((Q(1, 25), Q(10**6)), (Q(1, 20), Q(10**6))):
        worst, at = 0, None
        for k in range(1, 400):                           # beta = g + mu + F (1 + g T), F on a logarithmic grid
            T = sum(Q(1) / (1 + mu) ** j for j in (1, 2, 3))
            F = Q(round(10**9 * 10 ** (-6 + 9 * k / 400)), 10**9)
            n = right_half_plane(charpoly(g + mu + F * (1 + g * T), g, mu, (Q(1),) * 3))
            if n > worst:
                worst, at = n, F
        print(f"mu = {mu}, gamma = {g}: most roots with positive real part over 399 values of beta: {worst}, at beta y* = {at}")

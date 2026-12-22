"""Shared pieces of the independent review of pull request 24 (own derivation, no author code).

A model is built backwards from its endemic equilibrium: choose x*, y*, z* > 0 with sum 1 and any
irreducible W >= 0, then gamma and delta follow. Every model with an endemic equilibrium arises so.
"""
from fractions import Fraction as Q


def rates(W, xs, ys, zs):
    n = len(xs)
    g = [xs[i] * sum(W[i][j] * ys[j] for j in range(n)) / ys[i] for i in range(n)]
    d = [g[i] * ys[i] / zs[i] for i in range(n)]
    return g, d


def det(M):
    M = [r[:] for r in M]
    n, out = len(M), Q(1)
    for k in range(n):
        p = next((i for i in range(k, n) if M[i][k] != 0), None)
        if p is None:
            return Q(0)
        if p != k:
            M[k], M[p], out = M[p], M[k], -out
        out *= M[k][k]
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            if f != 0:
                M[i] = [a - f * b for a, b in zip(M[i], M[k])]
    return out


def balance_weights(W, xs, ys):
    """Exact c with equal row and column sums of c_i x_i* W_ij y_j*, by the matrix-tree theorem:
    c_i is the i-th principal cofactor of the graph Laplacian, a sum of products of positive edges."""
    n = len(xs)
    M = [[xs[i] * W[i][j] * ys[j] for j in range(n)] for i in range(n)]
    L = [[(sum(M[i][k] for k in range(n) if k != i) if i == j else -M[i][j]) for j in range(n)]
         for i in range(n)]
    c = [det([[L[a][b] for b in range(n) if b != i] for a in range(n) if a != i]) if n > 1 else Q(1)
         for i in range(n)]
    for i in range(n):
        assert sum(c[i] * M[i][j] for j in range(n)) == sum(c[j] * M[j][i] for j in range(n))
    return c


def terms(W, xs, ys, zs, c, x, z, lns, lnu, lnv, control=None):
    """(V' straight from the model, claimed right-hand side). Works for symbols and numbers.
    lns, lnu, lnv are the logarithms of x/x*, z/z*, y/y*; `control` plants a mistake."""
    n = len(xs)
    g, d = rates(W, xs, ys, zs)
    y = [1 - x[i] - z[i] for i in range(n)]
    direct = claimed = 0
    for i in range(n):
        F = sum(W[i][j] * y[j] for j in range(n))
        dy, dz = x[i] * F - g[i] * y[i], g[i] * y[i] - d[i] * z[i]
        dx = -dy - dz
        wz = zs[i] if control == "V: weight z* instead of y*" else ys[i]
        gx = (x[i] - xs[i]) if control == "V: square in x" else (1 - xs[i] / x[i])
        direct += c[i] * (gx * dx + (1 - ys[i] / y[i]) * dy + wz * lnu[i] * dz)
        s, u, v = x[i] / xs[i], z[i] / zs[i], y[i] / ys[i]
        B = c[i] * g[i] * ys[i]
        for j in range(n):
            a = s * (y[j] / ys[j]) / v
            claimed -= c[i] * xs[i] * W[i][j] * ys[j] * (a - 1 - (lns[i] + lnv[j] - lnv[i]))
        first = (1 - xs[i]) if control == "formula: 1-x* instead of 1-x" else (1 - x[i])
        claimed -= B * (first * (u / s - 1 - lnu[i] + lns[i]) + (1 - xs[i]) * (u * lnu[i] - u + 1)
                        + xs[i] * (s * lns[i] - s + 1))
    return direct, claimed


def value(xs, ys, zs, c, x, y, z, log):
    """V itself."""
    return sum(c[i] * (x[i] - xs[i] - xs[i] * log(x[i] / xs[i]) + y[i] - ys[i] - ys[i] * log(y[i] / ys[i])
                       + ys[i] * (z[i] * log(z[i] / zs[i]) - z[i] + zs[i])) for i in range(len(xs)))

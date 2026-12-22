"""Point 2: exact check of the formula for V' with the explicit weights.

(a) symbolic, for every number n of cities at once (city-wise identity);
(b) fully expanded symbolic check for n = 1, 2, 3;
(c) exact rational evaluation of definition and formula, n = 1..6;
(d) negative control: a wrong coefficient must be detected;
(e) existence of c: exact kernel for random irreducible patterns, and a
    reducible pattern where no positive c exists.
"""
import random
from fractions import Fraction as Q

import sympy as sp


def city_identity():
    """One city, neighbours entering only through L = sum_j beta_ij v_j.

    With B_i = sum_j beta_ij (row sum) the claim is
      V'_i = s_i B_i - s_i L_i / v_i - (s_i-1)^2 L_i
             - b_i (gamma_i+delta_i)(z_i-z_i*)^2 + (L_i - B_i v_i).
    Summing over i, sum_i (L_i - B_i v_i) = 0 iff column sums = row sums.
    """
    s, v, L, c, d, g, xs, dz = sp.symbols("s v L c delta gamma xs dz", positive=True)
    ys = sp.Symbol("ys", positive=True)
    zs = g * ys / d  # equilibrium: gamma y* = delta z*
    B = c * g * ys  # row sum: c x* sum_j W_ij y_j* = c gamma y*
    x, y, z = xs * s, ys * v, zs + dz
    # simplex constraint x+y+z = x*+y*+z* eliminates dz
    dz_val = xs + ys - x - y
    a, b = c / xs, c * d / (xs * g)
    infection = s * L / c  # x_i sum_j W_ij y_j
    xdot = -infection + d * z
    ydot = infection - g * y
    zdot = g * y - d * z
    lhs = a * (x - xs) * xdot + b * (z - zs) * zdot + c * (1 - ys / y) * ydot
    rhs = s * B - s * L / v - (s - 1) ** 2 * L - b * (g + d) * dz**2 + (L - B * v)
    return sp.simplify((lhs - rhs).subs(dz, dz_val)) == 0


def full_symbolic(n):
    """beta = weighted sum of all directed cycles: every matrix with equal row
    and column sums (nonnegative) is of this form."""
    from itertools import combinations, permutations
    beta = sp.zeros(n, n)
    k = 0
    for r in range(1, n + 1):
        for nodes in combinations(range(n), r):
            for rest in permutations(nodes[1:]):
                cyc = (nodes[0],) + rest
                t = sp.Symbol(f"t{k}", positive=True)
                k += 1
                for p, q in zip(cyc, cyc[1:] + cyc[:1]):
                    beta[p, q] += t
    S = lambda name: sp.symbols(f"{name}1:{n+1}", positive=True)
    c, d, g, xs, s, v = map(S, ["c", "d", "g", "X", "s", "v"])
    ys = [sum(beta[i, :]) / (c[i] * g[i]) for i in range(n)]
    lhs = rhs = 0
    for i in range(n):
        zs = g[i] * ys[i] / d[i]
        x, y = xs[i] * s[i], ys[i] * v[i]
        z = zs + xs[i] + ys[i] - x - y
        inf = sum(s[i] * beta[i, j] * v[j] for j in range(n)) / c[i]
        a, b = c[i] / xs[i], c[i] * d[i] / (xs[i] * g[i])
        lhs += (a * (x - xs[i]) * (-inf + d[i] * z) + b * (z - zs) * (g[i] * y - d[i] * z)
                + c[i] * (1 - 1 / v[i]) * (inf - g[i] * y))
        rhs -= b * (g[i] + d[i]) * (z - zs) ** 2
        for j in range(n):
            rhs += beta[i, j] * (s[i] * (1 - v[j] / v[i]) - (s[i] - 1) ** 2 * v[j])
    return sp.cancel(sp.together(sp.expand(lhs - rhs))) == 0


def left_kernel(M):
    """Exact solution space of c_j * rowsum_j(M) = sum_i c_i M_ij."""
    n = len(M)
    A = sp.Matrix(n, n, lambda j, i: sp.Rational(M[i][j].numerator, M[i][j].denominator)
                  - (sum(sp.Rational(m.numerator, m.denominator) for m in M[j]) if i == j else 0))
    return A.nullspace()


def random_system(rnd, n, sparse):
    """Random rational system built around a rational equilibrium."""
    q = lambda: Q(rnd.randint(1, 60), rnd.randint(1, 60))
    while True:
        W = [[q() if (j == (i + 1) % n or not sparse or rnd.random() < 0.3) else Q(0)
              for j in range(n)] for i in range(n)]
        d = [q() for _ in range(n)]
        g = [q() for _ in range(n)]
        x = [Q(rnd.randint(1, 98), 100) for _ in range(n)]
        y = [(1 - x[i]) * d[i] / (g[i] + d[i]) for i in range(n)]
        # rescale rows of W so that x_i (W y)_i = gamma_i y_i holds exactly
        for i in range(n):
            f = g[i] * y[i] / (x[i] * sum(W[i][j] * y[j] for j in range(n)))
            W[i] = [f * w for w in W[i]]
        return W, g, d, x, y


def exact_values(rnd, W, g, d, xs, ys, tamper=False):
    n = len(g)
    M = [[xs[i] * W[i][j] * ys[j] for j in range(n)] for i in range(n)]
    ker = left_kernel(M)
    assert len(ker) == 1, "c not unique up to scaling"
    c = [Q(int(t.p), int(t.q)) for t in ker[0] / ker[0][0]]
    assert min(c) > 0, "c not positive"
    zs = [g[i] * ys[i] / d[i] for i in range(n)]
    beta = [[c[i] * M[i][j] for j in range(n)] for i in range(n)]
    p = [[rnd.randint(1, 1000) for _ in range(3)] for _ in range(n)]
    x, y, z = ([Q(p[i][k], sum(p[i])) for i in range(n)] for k in range(3))
    lhs = rhs = Q(0)
    for i in range(n):
        inf = x[i] * sum(W[i][j] * y[j] for j in range(n))
        a, b = c[i] / xs[i], c[i] * d[i] / (xs[i] * g[i])
        lhs += (a * (x[i] - xs[i]) * (d[i] * z[i] - inf)
                + b * (z[i] - zs[i]) * (g[i] * y[i] - d[i] * z[i])
                + c[i] * (1 - ys[i] / y[i]) * (inf - g[i] * y[i]))
        rhs -= b * (g[i] + (2 if tamper else 1) * d[i]) * (z[i] - zs[i]) ** 2
        for j in range(n):
            s, r = x[i] / xs[i], y[j] / ys[j]
            rhs += beta[i][j] * (s * (1 - r * ys[i] / y[i]) - (s - 1) ** 2 * r)
    return lhs, rhs


def main():
    print("(a) city-wise identity, all n:", city_identity())
    for n in (1, 2, 3):
        print(f"(b) full symbolic n={n}:", full_symbolic(n), flush=True)
    rnd = random.Random(20261222)
    ok = bad_detected = total = 0
    for n in range(1, 7):
        for k in range(50):
            sys_ = random_system(rnd, n, sparse=k % 2 == 0)
            l, r = exact_values(rnd, *sys_)
            ok += l == r
            l, r = exact_values(rnd, *sys_, tamper=True)
            bad_detected += l != r
            total += 1
    print(f"(c) exact equality in {ok} of {total} random rational cases (n=1..6);"
          f" (e) c unique and positive in all of them")
    print(f"(d) tampered formula rejected in {bad_detected} of {total}")
    M = [[Q(1), Q(0)], [Q(1), Q(1)]]  # city 2 is infected by city 1, not vice versa
    print("(e) reducible example, kernel:", [list(k) for k in left_kernel(M)])


if __name__ == "__main__":
    main()

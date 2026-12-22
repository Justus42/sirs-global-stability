"""Review of PR 4, points 2 and 3, in exact rational arithmetic (standard library only).

(a) formula for V' against the definition, with own random systems (n = 1..5)
(b) limit y -> 0 for two cities, sign at z = z*, bound at z_1 != z_2
(c) identical cities: the example of the note, the sufficient condition, and z = z*
(d) existence and uniqueness of c on random irreducible patterns
"""
import random
from fractions import Fraction as Q

rnd = random.Random(987)


def weights_c(M):
    """c with c_j sum_k M_jk = sum_i c_i M_ij by Gaussian elimination, c_0 = 1.
    Returns None if the solution space is not one-dimensional."""
    n = len(M)
    A = [[M[i][j] - (sum(M[j]) if i == j else 0) for i in range(n)] for j in range(n)]
    piv, r = [], 0
    for col in range(n):
        p = next((k for k in range(r, n) if A[k][col] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        A[r] = [v / A[r][col] for v in A[r]]
        for k in range(n):
            if k != r:
                A[k] = [a - A[k][col] * b for a, b in zip(A[k], A[r])]
        piv.append(col)
        r += 1
    if r != n - 1:
        return None
    free = next(c for c in range(n) if c not in piv)
    c = [Q(0)] * n
    c[free] = Q(1)
    for k, col in enumerate(piv):
        c[col] = -A[k][free]
    return c


def system(n, dense=0.5):
    """Random irreducible W with a prescribed rational equilibrium."""
    r = lambda: Q(rnd.randint(1, 99), rnd.randint(1, 99))
    perm = rnd.sample(range(n), n)
    links = {(perm[k], perm[(k + 1) % n]) for k in range(n)}
    x = [Q(rnd.randint(1, 99), 100) for _ in range(n)]
    g, d = [r() for _ in range(n)], [r() for _ in range(n)]
    y = [(1 - x[i]) * d[i] / (g[i] + d[i]) for i in range(n)]
    W = [[r() if (i, j) in links or rnd.random() < dense else Q(0) for j in range(n)] for i in range(n)]
    for i in range(n):
        f = g[i] * y[i] / (x[i] * sum(a * b for a, b in zip(W[i], y)))
        W[i] = [f * v for v in W[i]]
    return W, g, d, x, y


def vdot(W, g, d, xs, ys, c, y, z):
    """V' from its definition with a = c/x*, b = c delta/(x* gamma)."""
    t = Q(0)
    for i in range(len(g)):
        x, zs = 1 - y[i] - z[i], g[i] * ys[i] / d[i]
        assert min(x, y[i], z[i]) > 0
        inf = x * sum(a * b for a, b in zip(W[i], y))
        dx, dy, dz = d[i] * z[i] - inf, inf - g[i] * y[i], g[i] * y[i] - d[i] * z[i]
        t += c[i] / xs[i] * (x - xs[i]) * dx + c[i] * d[i] / (xs[i] * g[i]) * (z[i] - zs) * dz
        t += c[i] * (1 - ys[i] / y[i]) * dy
    return t


def formula(W, g, d, xs, ys, c, y, z):
    n, t = len(g), Q(0)
    s = [(1 - y[i] - z[i]) / xs[i] for i in range(n)]
    v = [y[i] / ys[i] for i in range(n)]
    for i in range(n):
        t -= c[i] * d[i] / (xs[i] * g[i]) * (g[i] + d[i]) * (z[i] - g[i] * ys[i] / d[i]) ** 2
        for j in range(n):
            b = c[i] * xs[i] * W[i][j] * ys[j]
            t += b * (s[i] * (1 - v[j] / v[i]) - (s[i] - 1) ** 2 * v[j])
    return t


def simplex():
    p = [rnd.randint(1, 999) for _ in range(3)]
    return Q(p[0], sum(p)), Q(p[1], sum(p))


def main():
    ok = pos = tot = 0
    for n in range(1, 6):
        for _ in range(100):
            S = system(n)
            W, g, d, xs, ys = S
            c = weights_c([[xs[i] * W[i][j] * ys[j] for j in range(n)] for i in range(n)])
            tot += 1
            if c is None or min(c) <= 0:
                continue
            pos += 1
            y, z = zip(*[simplex() for _ in range(n)])
            ok += vdot(*S, c, y, z) == formula(*S, c, y, z)
    print(f"(a) formula = definition: {ok}/{tot}; (d) c unique and positive: {pos}/{tot}")

    lim = sign = 0
    for _ in range(300):
        S = system(2)
        W, g, d, xs, ys = S
        c = weights_c([[xs[i] * W[i][j] * ys[j] for j in range(2)] for i in range(2)])
        zs = [g[i] * ys[i] / d[i] for i in range(2)]
        t, z = Q(rnd.randint(1, 50), rnd.randint(1, 50)), [Q(rnd.randint(1, 99), 100) for _ in range(2)]
        s = [(1 - z[i]) / xs[i] for i in range(2)]
        L = c[0] * xs[0] * W[0][1] * ys[1] * (s[0] + s[1] - s[0] * t - s[1] / t) - sum(
            c[i] * d[i] / (xs[i] * g[i]) * (g[i] + d[i]) * (z[i] - zs[i]) ** 2 for i in range(2))
        diffs = [abs(vdot(*S, c, [r * ys[0], r * t * ys[1]], z) - L) for r in (Q(1, 10**12), Q(1, 10**15))]
        lim += diffs[1] <= diffs[0] / 500  # error is O(rho)
        # z = z*: positive somewhere iff y1*/x1* != y2*/x2*
        s = [1 + ys[i] / xs[i] for i in range(2)]
        if s[0] != s[1]:
            t = (1 + s[1] / s[0]) / 2  # lies strictly between 1 and s2/s1: bracket > 0
            assert s[0] + s[1] - s[0] * t - s[1] / t > 0
            sign += vdot(*S, c, [Q(1, 10**40) * ys[0], Q(1, 10**40) * t * ys[1]], zs) > 0
        else:
            sign += 1
    print(f"(b) limit confirmed: {lim}/300; V' > 0 at z = z*, y -> 0 for different cities: {sign}/300")

    # identical cities
    W = [[Q(5)] * 2] * 2
    g, d, xs, ys = [Q(1)] * 2, [Q(1, 100)] * 2, [Q(1, 10)] * 2, [Q(9, 1010)] * 2
    assert xs[0] * sum(W[0]) == g[0] and xs[0] + ys[0] + g[0] * ys[0] / d[0] == 1
    v = vdot(W, g, d, xs, ys, [Q(1)] * 2, [Q(1, 10**6), Q(185, 10**9)], [Q(71, 100), Q(99, 100)])
    print(f"(c) example of the note: V' = {float(v):.10f}, positive: {v > 0}")
    cond = hit = bad = 0
    for _ in range(3000):
        x = Q(rnd.randint(1, 99), 100)
        gm, dl = Q(rnd.randint(1, 99), 50), Q(1, rnd.randint(1, 400))
        tot_w = gm / x
        w12 = tot_w * Q(rnd.randint(1, 99), 100)
        W = [[tot_w - w12, w12], [w12, tot_w - w12]]
        y = (1 - x) * dl / (gm + dl)
        S = (W, [gm] * 2, [dl] * 2, [x] * 2, [y] * 2)
        zs = gm * y / dl
        # at z = z* never positive
        u = [Q(rnd.randint(1, 999), 1000) * (1 - zs) for _ in range(2)]
        bad += vdot(*S, [Q(1)] * 2, u, [zs] * 2) > 0
        lhs, rhs = w12 * gm * x * (1 - x) / (x + y), 2 * (gm + dl) ** 2
        if lhs > rhs:
            cond += 1
            for k in range(1, 12):
                e = min(zs, 1 - zs) / 10**k
                z = [zs + e, zs - e]
                r = (1 - z[1]) / (1 - z[0])
                t = Q(int((r.numerator / r.denominator) ** 0.5 * 10**15), 10**15) if k < 5 else (1 + r) / 2
                if vdot(*S, [Q(1)] * 2, [Q(1, 10**60) * y, Q(1, 10**60) * t * y], z) > 0:
                    hit += 1
                    break
    print(f"    sufficient condition met: {cond}, V' > 0 found: {hit}; violations at z = z*: {bad}/3000")
    print("    reducible M = [[1,0],[1,1]]: c =", [str(q) for q in weights_c([[Q(1), Q(0)], [Q(1), Q(1)]]) or []])


main()

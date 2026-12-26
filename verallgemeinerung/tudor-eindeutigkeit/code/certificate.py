"""Rigorous check of the three examples (Arb ball arithmetic through python-flint, and exact fractions).

For every example:
 1. Tudor's hypotheses, exactly: balance (2.3a), (2.3b), rho_n = 0, eps_i = 0, gamma_i > theta_i, S(A) > 0.
 2. Three disjoint boxes in (S, I)-space, each with exactly one equilibrium (Krawczyk test), all I_i > 0.
 3. Eigenvalues of the Jacobian at each of them, enclosed in balls.
Positive control: the same code finds exactly one equilibrium when lam[2][1] = 0 in Example 1.
Negative control: the Krawczyk test must fail on a box that contains no equilibrium.
"""
from fractions import Fraction as Q
import random
import sys

from flint import acb_mat, arb, arb_mat, ctx, fmpq

from examples import EXAMPLES, example_1

ctx.prec = 200


def ball(q):
    return arb(fmpq(q.numerator, q.denominator))


def field(ex, z):
    """Right-hand side of Tudor (2.4) with eps = 0.  Works for Fraction, float and arb entries."""
    n = ex["n"]
    S, I = z[:n], z[n:]
    d, c = ex["d"], ex["c"]
    dS, dI = [], []
    for i in range(n):
        J = sum(c[i][j] * I[j] for j in range(n))
        inS = (1 - ex["phi"]) if i == 0 else S[i - 1]
        inI = 0 if i == 0 else I[i - 1]
        dS.append(d[i] * inS - (d[i] + ex["theta"][i] + J) * S[i])
        dI.append(J * S[i] + d[i] * inI - (d[i] + ex["gamma"][i]) * I[i])
    return dS + dI


def jacobian(ex, z):
    n = ex["n"]
    S, I = z[:n], z[n:]
    d, c = ex["d"], ex["c"]
    M = [[0 * S[0] for _ in range(2 * n)] for _ in range(2 * n)]
    for i in range(n):
        J = sum(c[i][j] * I[j] for j in range(n))
        M[i][i] = M[i][i] - d[i] - ex["theta"][i] - J
        M[n + i][i] = M[n + i][i] + J
        M[n + i][n + i] = M[n + i][n + i] - d[i] - ex["gamma"][i]
        for j in range(n):
            M[i][n + j] = M[i][n + j] - c[i][j] * S[i]
            M[n + i][n + j] = M[n + i][n + j] + c[i][j] * S[i]
        if i:
            M[i][i - 1] = M[i][i - 1] + d[i]
            M[n + i][n + i - 1] = M[n + i][n + i - 1] + d[i]
    return M


def convert(ex, f):
    out = dict(ex)
    for key in ("d", "theta", "gamma"):
        out[key] = [f(v) for v in ex[key]]
    out["phi"] = f(ex["phi"])
    out["c"] = [[f(v) for v in row] for row in ex["c"]]
    return out


def steady(fx, J):
    """S and I that belong to forces of infection J (floats)."""
    s, p, S, I = 1 - fx["phi"], 0.0, [], []
    for i in range(fx["n"]):
        s = fx["d"][i] * s / (fx["d"][i] + fx["theta"][i] + J[i])
        p = (J[i] * s + fx["d"][i] * p) / (fx["d"][i] + fx["gamma"][i])
        S.append(s)
        I.append(p)
    return S, I


def solve(M, b):
    """Gaussian elimination in floats or arb midpoints."""
    m = [row[:] + [v] for row, v in zip(M, b)]
    k = len(b)
    for i in range(k):
        p = max(range(i, k), key=lambda r: abs(m[r][i]))
        m[i], m[p] = m[p], m[i]
        for r in range(i + 1, k):
            f = m[r][i] / m[i][i]
            m[r] = [a - f * b_ for a, b_ in zip(m[r], m[i])]
    x = [0.0] * k
    for i in reversed(range(k)):
        x[i] = (m[i][k] - sum(m[i][j] * x[j] for j in range(i + 1, k))) / m[i][i]
    return x


def guesses(ex, tries=400):
    """Floating point only: candidate equilibria from random starts of Newton's method."""
    fx, n, rng, found = convert(ex, float), ex["n"], random.Random(1), []
    for _ in range(tries):
        S, I = steady(fx, [10 ** rng.uniform(-4, 1) for _ in range(n)])
        z = S + I
        try:
            for _ in range(60):
                step = solve(jacobian(fx, z), field(fx, z))
                z = [a - s for a, s in zip(z, step)]
                if max(map(abs, step)) < 1e-15:
                    break
            else:
                continue
        except (ZeroDivisionError, OverflowError):
            continue
        if min(z) > 1e-9 and max(z) <= 1 and all(max(abs(a - b) for a, b in zip(z, w)) > 1e-7 for w in found):
            found.append(z)
    return sorted(found, key=lambda z: z[n])


def krawczyk(ax, mid, rad):
    """Return a smaller box with the unique zero in the box mid +- rad, or None if the test fails."""
    k = len(mid)
    centre = arb_mat(k, 1, mid)
    box = [m + arb(0, rad) for m in mid]
    Y = arb_mat(jacobian(ax, mid)).inv()
    Y = arb_mat(k, k, [arb(v.mid()) for v in Y.entries()])
    one = arb_mat(k, k, [arb(int(i == j)) for i in range(k) for j in range(k)])
    R = one - Y * arb_mat(jacobian(ax, box))
    K = centre - Y * arb_mat(k, 1, field(ax, mid)) + R * arb_mat(k, 1, [arb(0, rad)] * k)
    K = K.entries()
    return K if all(b.contains_interior(v) for b, v in zip(box, K)) else None


def certify(ex, z, rad=1e-9):
    ax = convert(ex, ball)
    box = krawczyk(ax, [arb(v) for v in z], rad)
    if box is None:
        return None
    for _ in range(6):                                  # refine around the midpoint
        mid = [arb(v.mid()) for v in box]
        r = max(float(v.rad()) for v in box) * 4 + 1e-55
        new = krawczyk(ax, mid, r)
        if new is None:
            break
        box = new
    return box


def growth_bound(ex):
    """Exact proof of S(A) > 0: v > 0 with A v >= c v, c > 0 (A is nonnegative off the diagonal)."""
    n, d, c = ex["n"], ex["d"], ex["c"]
    S0, s = [], 1 - ex["phi"]
    for i in range(n):
        s = d[i] * s / (d[i] + ex["theta"][i])
        S0.append(s)
    A = [[S0[i] * c[i][j] - (d[i] + ex["gamma"][i] if i == j else 0) + (d[i] if j == i - 1 else 0)
          for j in range(n)] for i in range(n)]
    v = [1.0] * n
    for _ in range(3000):
        w = [v[i] + 0.002 * sum(float(A[i][j]) * v[j] for j in range(n)) for i in range(n)]
        v = [x / max(w) for x in w]
    v = [Q(x).limit_denominator(10 ** 9) for x in v]
    assert min(v) > 0
    return min(sum(A[i][j] * v[j] for j in range(n)) / v[i] for i in range(n))


def hypotheses(ex):
    n, N, rho, mu, d = ex["n"], ex["N"], ex["rho"], ex["mu"], ex["d"]
    ok = rho[-1] == 0 and all(r > 0 for r in rho[:-1]) and min(mu) >= 0
    ok &= all(rho[i - 1] * N[i - 1] / N[i] == rho[i] + mu[i] for i in range(1, n))            # (2.3b)
    ok &= N[0] * d[0] == 1 == sum(mu[i] * N[i] for i in range(n))                             # (2.3a): births = deaths
    ok &= all(g > t >= 0 for g, t in zip(ex["gamma"], ex["theta"])) and 0 <= ex["phi"] < 1
    return ok


def main():
    good = True
    for make in EXAMPLES:
        ex = make()
        n = ex["n"]
        print(f"== {ex['name']}")
        print("  N     =", *ex["N"])
        print("  rho   =", *ex["rho"])
        print("  mu    =", *ex["mu"])
        print("  theta =", *ex["theta"], "  phi =", ex["phi"], "  gamma =", *ex["gamma"])
        for row in ex["lam"]:
            print("  lambda:", *row)
        hyp, c = hypotheses(ex), growth_bound(ex)
        mutual = all(ex["lam"][i][j] * ex["N"][j] == ex["lam"][j][i] * ex["N"][i] for i in range(n) for j in range(n))
        print(f"  Tudor's hypotheses: {hyp}   S(A) >= {float(c):.3f} > 0: {c > 0}   mutual contacts: {mutual}")
        boxes = [certify(ex, z) for z in guesses(ex)]
        assert all(b is not None for b in boxes)
        assert all(any(not a.overlaps(b) for a, b in zip(p, q)) for i, p in enumerate(boxes) for q in boxes[:i])
        print(f"  equilibria with all I_i > 0, proved to exist and to be different: {len(boxes)}")
        pattern = []
        for b in boxes:
            assert all(v > 0 for v in b)
            eig = acb_mat(arb_mat(jacobian(convert(ex, ball), b))).eig()
            pos, neg = sum(1 for e in eig if e.real > 0), sum(1 for e in eig if e.real < 0)
            assert pos + neg == 2 * n
            lead = max(eig, key=lambda e: float(e.real.mid()))
            pattern.append(pos)
            err = max(float(v.rad()) for v in b)
            print("   S =", *(f"{float(v.mid()):.8f}" for v in b[:n]))
            print("   I =", *(f"{float(v.mid()):.8f}" for v in b[n:]), f"  (error < {err:.0e})")
            print(f"      eigenvalues with positive real part: {pos} of {2 * n}, leading {float(lead.real.mid()):+.6f} "
                  f"{float(lead.imag.mid()):+.6f} i (error < {float(lead.real.rad()):.0e})")
        good &= hyp and c > 0 and len(boxes) >= 3 and sorted(pattern) == [0, 0, 1]
    ex = example_1()
    ex["lam"][2][1] = ex["c"][2][1] = Q(0)
    k = len(guesses(ex))
    print("== Controls")
    print("  Example 1 without lambda_32 (then only three groups can catch the infection by contact), equilibria found:", k)
    z = guesses(example_1())[0]
    z[0] += 1e-6
    neg = certify(example_1(), z) is None
    print("  Krawczyk test fails on a box without equilibrium:", neg)
    good &= k == 1 and neg
    print("ALL CHECKS PASSED" if good else "FAILED")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())

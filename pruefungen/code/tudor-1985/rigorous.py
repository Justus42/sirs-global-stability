"""Rigorous check of the three-group example against Tudor's conjecture (p. 143).

Everything that is asserted is decided in exact rational arithmetic. Floating
point is used only to guess approximate eigenvalues.

Eigenvalues: characteristic polynomial p by Faddeev-LeVerrier (exact), then
Weierstrass discs: for distinct centres z_k and W_k = p(z_k)/prod_{j!=k}(z_k-z_j),
every root lies in the union of the discs |z-z_k| <= n|W_k|, and pairwise disjoint
discs contain exactly one root each. A second route encloses the eigenvalues
of the Jacobian with ball arithmetic (Arb via python-flint).

Usage: python3 rigorous.py
"""
from fractions import Fraction as F
from math import isqrt

import numpy as np

from tudor_model import Tudor


def charpoly(M):
    """Coefficients c[0..n] of det(x - M) = sum c[k] x^k, exact."""
    n = len(M)
    c = [F(0)] * (n + 1)
    c[n] = F(1)
    B = [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        for i in range(n):
            B[i][i] += c[n - k + 1]
        B = [[sum(M[i][l] * B[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c[n - k] = -sum(B[i][i] for i in range(n)) / k
    assert all(B[i][j] == (-c[0] if i == j else 0) for i in range(n) for j in range(n))
    return c


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def sqrt_up(q):
    """Rational upper bound of sqrt(q), q >= 0."""
    s = 10 ** 40
    return F(isqrt(q.numerator * s * s // q.denominator) + 1, s)


def discs(c):
    """Rational centres and radii, one disc per root, using exact arithmetic."""
    import mpmath
    mpmath.mp.dps = 40
    n = len(c) - 1
    approx = mpmath.polyroots([mpmath.mpf(a.numerator) / a.denominator for a in reversed(c)],
                              maxsteps=500, extraprec=400)
    z = [(F(int(mpmath.nint(r.real * 10 ** 25)), 10 ** 25),
          F(int(mpmath.nint(r.imag * 10 ** 25)), 10 ** 25)) for r in approx]
    out = []
    for k in range(n):
        val = (F(0), F(0))
        for a in reversed(c):
            val = cmul(val, z[k])
            val = (val[0] + a, val[1])
        den = (F(1), F(0))
        for j in range(n):
            if j != k:
                den = cmul(den, (z[k][0] - z[j][0], z[k][1] - z[j][1]))
        w2 = (val[0] ** 2 + val[1] ** 2) / (den[0] ** 2 + den[1] ** 2)
        out.append((z[k], n * sqrt_up(w2)))
    for i in range(n):
        for j in range(i):
            (a, r), (b, s) = out[i], out[j]
            assert (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 > (r + s) ** 2, "discs overlap"
    return sorted(out, key=lambda d: -d[0][0])


def arb_eigenvalues(M):
    import flint
    flint.ctx.prec = 200
    A = flint.acb_mat([[flint.acb(flint.arb(flint.fmpq(F(v).numerator, F(v).denominator)))
                        for v in row] for row in M])
    return sorted(A.eig(algorithm="rump"), key=lambda e: -float(e.real.mid()))


def lower_bound_S_of_A(A):
    """A has nonnegative off-diagonal entries. If v > 0 and A v >= c v, then S(A) >= c."""
    n = len(A)
    assert all(A[i][j] >= 0 for i in range(n) for j in range(n) if i != j)
    ev, V = np.linalg.eig(np.array([[float(x) for x in r] for r in A]))
    v = np.abs(V[:, np.argmax(ev.real)].real)
    v = [F(int(round(x * 10 ** 9)), 10 ** 9) for x in v / v.max()]
    assert all(x > 0 for x in v)
    return min(sum(A[i][j] * v[j] for j in range(n)) / v[i] for i in range(n))


def show(q, d=12):
    return f"{float(q):.{d}g}"


def check(name, m, x, need_unstable=2):
    n = m.n
    print(f"== {name}")
    print("   N    ", [str(v) for v in m.N], "  rho", [str(v) for v in m.rho], "  mu", [str(v) for v in m.mu])
    print("   gamma", [str(v) for v in m.gam], "  theta", [str(v) for v in m.theta],
          "  eps", [str(v) for v in m.eps], "  phi", str(m.phi))
    print("   lambda", [[str(v) for v in r] for r in m.lam])
    assert all(isinstance(v, (F, int)) for r in m.lam for v in r)
    assert all(d == 0 for d in m.group_size_defects())
    print("   (2.3b) and rho_n = 0: hold exactly;  births per N_1 by (2.3a):", m.rho[0] + m.mu[0])
    assert all(e == 0 for e in m.eps) and all(g > t for g, t in zip(m.gam, m.theta))
    print("   eps_i = 0 and gamma_i > theta_i: yes")
    c = lower_bound_S_of_A(m.matrix_A())
    assert c > 0
    print("   S(A) >=", show(c), "> 0")
    assert all(v == 0 for v in m.rhs(x))
    S, I = x[:n], x[n:]
    assert all(s > 0 and i > 0 and s + i < 1 for s, i in zip(S, I))
    print("   equilibrium exact, interior of B:")
    print("     S =", [str(v) for v in S], [show(v, 6) for v in S])
    print("     I =", [str(v) for v in I], [show(v, 6) for v in I])
    J = m.jacobian(x)
    # the Jacobian is checked against the right-hand side, which is quadratic:
    for k in range(2 * n):
        e = [x[i] + (i == k) for i in range(2 * n)]
        f = [x[i] - (i == k) for i in range(2 * n)]
        assert all((a - b) / 2 == J[i][k] for i, (a, b) in enumerate(zip(m.rhs(e), m.rhs(f))))
    ds = discs(charpoly(J))
    unstable = 0
    for (re, im), r in ds:
        assert re - r > 0 or re + r < 0
        unstable += re - r > 0
        print(f"     eigenvalue in disc centre {show(re)} {float(im):+.12g} i, radius {float(r):.1e}")
    assert unstable == need_unstable, unstable
    print("   eigenvalues with positive real part:", unstable, " with zero real part: 0")
    try:
        arb = arb_eigenvalues(J)
        assert sum(bool(e.real > 0) for e in arb) == unstable
        assert sum(bool(e.real < 0) for e in arb) == 2 * n - unstable
        print("   Arb:", ", ".join(e.str(12) for e in arb[:2]), "... same count")
    except ImportError:
        print("   Arb: python-flint not installed, second route skipped")


def example(gam=100, J=8):
    """The example of pruefungen/pr-282.md, finding 5; lambda recomputed here from J."""
    q = F(3, 3 + J)
    a = F(3, 3 + gam)
    lam = (3 + gam) / (q ** 3 + a * q ** 2 + a ** 2 * q)
    m = Tudor([F(1)] * 3, [F(3), F(3), F(0)], [F(0), F(0), F(3)], [F(gam)] * 3, [[0, 0, lam]] * 3)
    S = [q, q ** 2, q ** 3]
    I = [J * S[0] / (3 + gam)]
    for k in (1, 2):
        I.append((J * S[k] + 3 * I[-1]) / (3 + gam))
    return m, S + I


def positive_example():
    """Same regime, but every parameter except eps and rho_3 is strictly positive."""
    N = [F(1), F(99, 100), F(98, 100)]
    rho = [F(3), F(3), F(0)]
    mu = [F(1, 50), 0, 0]
    mu[1] = rho[0] * N[0] / N[1] - rho[1]
    mu[2] = rho[1] * N[1] / N[2]
    gam, th, phi = [F(100)] * 3, [F(1, 100)] * 3, F(1, 100)
    J = F(8)
    g = [rho[i] + mu[i] for i in range(3)]
    S, I = [], []
    for i in range(3):
        S.append(g[i] * (S[-1] if i else 1 - phi) / (J + g[i] + th[i]))
        I.append((J * S[i] + (g[i] * I[-1] if i else 0)) / (g[i] + gam[i]))
    small = F(1)
    lam = [[small, small, (J * N[i] - small * (N[0] * I[0] + N[1] * I[1])) / (N[2] * I[2])]
           for i in range(3)]
    return Tudor(N, rho, mu, gam, lam, th, [F(0)] * 3, phi), S + I


if __name__ == "__main__":
    m, x = example()
    assert m.lam[0][2] == F(1454419637, 320301)
    assert x[:3] == [F(3, 11), F(9, 121), F(27, 1331)]
    check("example of pr-282, finding 5", m, x)
    check("same with all parameters strictly positive (eps = 0, rho_3 = 0 by the model)", *positive_example())
    check("control: gamma = 40, same force of infection, stable", *example(gam=40), need_unstable=0)
    print("all assertions passed")

"""Independent recheck of the examples in pull request 293 against Tudor (1985), p. 143.

Shares no code with pruefungen/code/tudor-1985 or pruefungen/code/pr-282. Standard library only, exact fractions.
Differences in method:
  * head counts X_i, Y_i, Z_i (susceptible, infective, removed) as in Tudor's (2.2), nine equations,
    instead of the six equations (2.4) for fractions. The three extra eigenvalues are -(rho_i + mu_i);
  * Jacobian by dual numbers;
  * characteristic polynomial from determinants (Bareiss) at integer points and interpolation;
  * number of roots with positive real part from a Sturm chain on the imaginary axis (argument principle);
  * enclosure: the disc |z - z0| <= n |p(z0) / p'(z0)| contains a root of a polynomial p of degree n;
  * S(A) > 0 from the sign of det(c - A): if it is negative, A has a real eigenvalue above c.

Usage: python3 recheck.py
"""
from fractions import Fraction as F


class Dual:
    """a + b*eps with eps^2 = 0"""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.a * o.a, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__


def flow(p, state):
    """Right-hand side of (2.2a), (2.2b) with constant group sizes N_i; eps_i = 0."""
    n = len(p["N"])
    X, Y, Z = state[:n], state[n:2 * n], state[2 * n:]
    births = sum(p["eta"][i] * p["N"][i] for i in range(n))
    dX, dY, dZ = [], [], []
    for i in range(n):
        new = sum((p["lam"][i][j] * Y[j] for j in range(n)), Dual(0)) * X[i] * (1 / F(p["N"][i]))
        leave = p["rho"][i] + p["mu"][i]
        up = (lambda W: p["rho"][i - 1] * W[i - 1]) if i else (lambda W: Dual(0))
        bx, bz = ((1 - p["phi"]) * births, p["phi"] * births) if i == 0 else (0, 0)
        dX.append(-new + up(X) - (leave + p["theta"][i]) * X[i] + bx)
        dY.append(new + up(Y) - (leave + p["gamma"][i]) * Y[i])
        dZ.append(up(Z) + p["theta"][i] * X[i] + p["gamma"][i] * Y[i] - leave * Z[i] + bz)
    return dX + dY + dZ


def jacobian(p, x):
    m = len(x)
    cols = [[d.b for d in flow(p, [Dual(x[i], i == k) for i in range(m)])] for k in range(m)]
    return [[cols[k][i] for k in range(m)] for i in range(m)]


def det(M):
    """Gaussian elimination with exact fractions and row exchange."""
    M, n, d = [list(map(F, r)) for r in M], len(M), F(1)
    for k in range(n):
        piv = next((i for i in range(k, n) if M[i][k] != 0), None)
        if piv is None:
            return F(0)
        if piv != k:
            M[k], M[piv], d = M[piv], M[k], -d
        d *= M[k][k]
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            M[i] = [a - f * b for a, b in zip(M[i], M[k])]
    return d


def shifted_det(M, c):
    return det([[(c if i == j else 0) - M[i][j] for j in range(len(M))] for i in range(len(M))])


def pmul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] += u * v
    return r


def charpoly(M):
    """Lowest degree first; interpolation of det(c - M) at c = 0..n (Newton form)."""
    n = len(M)
    t = [shifted_det(M, F(c)) for c in range(n + 1)]
    for k in range(1, n + 1):
        for i in range(n, k - 1, -1):
            t[i] = (t[i] - t[i - 1]) / k
    r, basis = [F(0)] * (n + 1), [F(1)]
    for k in range(n + 1):
        for i, b in enumerate(basis):
            r[i] += t[k] * b
        basis = pmul(basis, [F(-k), F(1)])
    assert r[n] == 1 and shifted_det(M, F(-7, 3)) == sum(a * F(-7, 3) ** i for i, a in enumerate(r))
    return r


def trim(a):
    while a and a[-1] == 0:
        a = a[:-1]
    return a


def sturm_changes(chain, side):
    """Sign changes of a chain at +infinity (side=1) or -infinity (side=-1)."""
    s = [(1 if q[-1] > 0 else -1) * (side ** (len(q) - 1)) for q in chain]
    return sum(u != v for u, v in zip(s, s[1:]))


def right_half_plane_roots(c):
    """Roots with Re > 0. Demands that no root lies on the imaginary axis.

    p(iy)/i^n = U(y) + i V(y) with U monic of degree n. Let k be the Cauchy index of V/U over the real line,
    computed by the Sturm chain of (U, V). Then roots(Re<0) - roots(Re>0) = -k; checked on known cases below.
    """
    n = len(c) - 1
    U, V = [F(0)] * (n + 1), [F(0)] * (n + 1)
    for k, a in enumerate(c):                       # i^(k-n): 1, -i, -1, i for (n-k) % 4 = 0, 1, 2, 3
        r = (n - k) % 4
        if r % 2 == 0:
            U[k] = a if r == 0 else -a
        else:
            V[k] = -a if r == 1 else a
    chain = [trim(U), trim(V)]
    while True:
        a, b = list(chain[-2]), chain[-1]
        while len(a) >= len(b):
            f, s = a[-1] / b[-1], len(a) - len(b)
            a = [x - (f * b[i - s] if i >= s else 0) for i, x in enumerate(a)][:-1]
        a = trim(a)
        if not a:
            break
        chain.append([-x for x in a])
    assert len(chain[-1]) == 1, "common factor: roots on the imaginary axis or symmetric to it"
    index = sturm_changes(chain, -1) - sturm_changes(chain, 1)
    assert (n + index) % 2 == 0
    return (n + index) // 2


def cplx(c, z):
    r = (F(0), F(0))
    for a in reversed(c):
        r = (r[0] * z[0] - r[1] * z[1] + a, r[0] * z[1] + r[1] * z[0])
    return r


def enclose(c, guess):
    """Newton from a guess, rounded to 30 decimals, then the rigorous radius n |p/p'|, bounded from above."""
    n, dc = len(c) - 1, [i * a for i, a in enumerate(c)][1:]
    z = guess
    for _ in range(60):
        p, d = cplx(c, z), cplx(dc, z)
        m = d[0] ** 2 + d[1] ** 2
        q = ((p[0] * d[0] + p[1] * d[1]) / m, (p[1] * d[0] - p[0] * d[1]) / m)
        z = tuple(F(round((u - v) * 10 ** 30), 10 ** 30) for u, v in zip(z, q))
    p, d = cplx(c, z), cplx(dc, z)
    r2 = n * n * (p[0] ** 2 + p[1] ** 2) / (d[0] ** 2 + d[1] ** 2)
    rad = F(1, 10 ** 24)
    assert r2 < rad ** 2
    return z, rad


def self_test():
    for roots, want in [((-1, -2, -3), 0), ((1, -2, -3), 1), ((1, 2, -3, -4, -5), 2), ((1, 2, 3, 4), 4)]:
        c = [F(1)]
        for r in roots:
            c = pmul(c, [F(-r), F(1)])
        assert right_half_plane_roots(c) == want
    for re, want in ((F(1, 100), 2), (F(-1, 100), 0)):   # a pair re +- 28 i together with -5, -6
        c = pmul(pmul([re * re + 784, -2 * re, F(1)], [F(5), F(1)]), [F(6), F(1)])
        assert right_half_plane_roots(c) == want
    print("self test of the root counter: passed")


def check(name, p, S, I, bound, want, guess):
    n = len(p["N"])
    N, rho, mu, gam, th, lam, phi = (p[k] for k in ("N", "rho", "mu", "gamma", "theta", "lam", "phi"))
    print("==", name)
    # (2.3a), (2.3b), the note on p. 137, gamma_i > theta_i
    assert rho[-1] == 0 and sum(e * k for e, k in zip(p["eta"], N)) == N[0] * (rho[0] + mu[0])
    assert all(rho[i - 1] * N[i - 1] == N[i] * (rho[i] + mu[i]) for i in range(1, n))
    assert all(g > t for g, t in zip(gam, th))
    zero = [k for k in ("N", "mu", "gamma", "theta", "eta") if min(p[k]) == 0]
    zero += ["lam"] * (min(map(min, lam)) == 0) + ["phi"] * (phi == 0) + ["rho_1..n-1"] * (min(rho[:-1]) == 0)
    print("   (2.3a), (2.3b), rho_n = 0, gamma_i > theta_i hold; parameters that vanish besides rho_n, eps:", zero or "none")
    # disease-free state and A from p. 139
    s = []
    for i in range(n):
        src = (1 - phi) * (rho[0] + mu[0]) if i == 0 else rho[i - 1] * N[i - 1] / N[i] * s[-1]
        s.append(src / (rho[i] + mu[i] + th[i]))
    A = [[lam[i][j] * N[j] / N[i] * s[i] - (i == j) * (rho[i] + mu[i] + gam[i])
          + (rho[i - 1] * N[i - 1] / N[i] if i and j == i - 1 else 0) for j in range(n)] for i in range(n)]
    assert shifted_det(A, F(bound)) < 0
    print(f"   det({bound} - A) < 0, hence S(A) > {bound}")
    x = [k * v for k, v in zip(N, S)] + [k * v for k, v in zip(N, I)] + [k * (1 - u - v) for k, u, v in zip(N, S, I)]
    assert all(v > 0 for v in x) and all(d.a == 0 for d in flow(p, [Dual(v) for v in x]))
    print("   given state is an exact equilibrium of (2.2) with S_i, I_i, R_i > 0")
    c = charpoly(jacobian(p, x))
    for i in range(n):                              # split off the three eigenvalues -(rho_i + mu_i)
        r, q = -(rho[i] + mu[i]), [F(0)] * (len(c) - 1)
        carry = F(0)
        for k in range(len(c) - 1, 0, -1):
            carry = c[k] + r * carry
            q[k - 1] = carry
        assert c[0] + r * carry == 0
        c = q
    k = right_half_plane_roots(c)
    assert len(c) == 2 * n + 1 and k == want
    print(f"   six eigenvalues of (2.4): {k} with positive real part, none on the imaginary axis")
    z, rad = enclose(c, guess)
    assert (z[0] - rad > 0) if want else (z[0] + rad < 0)
    print(f"   eigenvalue within {float(rad):.0e} of {float(z[0]):.15f} + {float(z[1]):.14f} i")


def main():
    self_test()
    o, z = F(1), F(0)
    # Example 2, numbers copied from the output in the pull request
    N = [F(1), F(99, 100), F(49, 50)]
    b = F(151, 50) / sum(N)                          # equal positive fertility, (2.3a)
    col = [F(14189586940344286236839, 3093989620779464022), F(425672840682284290805, 93757261235741334),
           F(13904820544686476956291, 3093989620779464022)]
    ex2 = dict(N=N, rho=[F(3), F(3), z], mu=[F(1, 50), F(1, 33), F(297, 98)], gamma=[F(100)] * 3, theta=[F(1, 100)] * 3,
               phi=F(1, 100), eta=[b] * 3, lam=[[o, o, v] for v in col])
    check("example 2 (positive parameters)", ex2, [F(14949, 55150), F(2989800, 40185599), F(4933170000, 241555635589)],
          [F(39864, 1893851), F(7502384868, 1172977449211), F(126285290644059756, 71191598914452320137)], 4307, 2, (F(0), F(28)))
    # Example 1 and its stable control
    for name, g, l, I, bound, want, guess in (
            ("example 1", 100, F(1454419637, 320301), [F(24, 1133), F(8208, 1283689), F(2562408, 1454419637)], 4440, 2, (F(0), F(28))),
            ("control gamma = 40", 40, F(105823817, 65961), [F(24, 473), F(3888, 223729), F(527688, 105823817)], 1564, 0, (F(0), F(18)))):
        p = dict(N=[o] * 3, rho=[F(3), F(3), z], mu=[z, z, F(3)], gamma=[F(g)] * 3, theta=[z] * 3, phi=z, eta=[o] * 3,
                 lam=[[z, z, l]] * 3)
        check(name, p, [F(3, 11), F(9, 121), F(27, 1331)], I, bound, want, guess)
    print("all assertions passed")


if __name__ == "__main__":
    main()

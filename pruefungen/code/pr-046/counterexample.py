"""Independent exact check of the instability claims in SATZ.md, section 5 (chains of infection stages, one city, mu = 0).

Own route: det(l*I - A) by evaluation at integers and Lagrange interpolation; right half plane roots counted with the
Cauchy index of p(i w), i.e. with a Sturm chain, not with Hurwitz determinants or the Routh array.  Fractions only.
The author's scripts are not imported."""
from fractions import Fraction as F


def trim(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def rem(a, b):
    a = a[:]
    while len(a) >= len(b):
        q = a[-1] / b[-1]
        for i in range(len(b)):
            a[len(a) - len(b) + i] -= q * b[i]
        a = a[:-1]
    return trim(a)


def det(M):
    M, s = [r[:] for r in M], F(1)
    for i in range(len(M)):
        p = next((k for k in range(i, len(M)) if M[k][i]), None)
        if p is None:
            return F(0)
        if p != i:
            M[i], M[p], s = M[p], M[i], -s
        s *= M[i][i]
        for k in range(i + 1, len(M)):
            t = M[k][i] / M[i][i]
            M[k] = [u - t * v for u, v in zip(M[k], M[i])]
    return s


def char(A):                                             # coefficients, lowest degree first
    n = len(A)
    pts = [F(k) for k in range(n + 1)]
    val = [det([[(t if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)]) for t in pts]
    out = [F(0)] * (n + 1)
    for k, t in enumerate(pts):
        b, w = [F(1)], val[k]
        for m, s in enumerate(pts):
            if m != k:
                b = [(b[i - 1] if i else 0) - s * (b[i] if i < len(b) else 0) for i in range(len(b) + 1)]
                w /= t - s
        out = [o + w * c for o, c in zip(out, b)]
    return out


def rhp(p):
    """(roots with Re > 0, roots on the imaginary axis) for monic p, exact."""
    n = len(p) - 1
    q = [c * [1, 1, -1, -1][k % 4] for k, c in enumerate(p)]      # p(iw) = re + i*im
    re = trim([c if k % 2 == 0 else F(0) for k, c in enumerate(q)])
    im = trim([c if k % 2 == 1 else F(0) for k, c in enumerate(q)])
    a, b = (re, im) if n % 2 == 0 else (im, re)                   # deg a = n > deg b
    ch = [a, b]
    while True:
        r = rem(ch[-2], ch[-1])
        if not r:
            break
        ch.append([-c for c in r])
    if len(ch[-1]) > 1:
        return None, "common factor: roots on the axis or symmetric"
    sgn = lambda c, side: (1 if c[-1] > 0 else -1) * (1 if side > 0 or len(c) % 2 else -1)
    var = lambda side: sum(sgn(u, side) != sgn(v, side) for u, v in zip(ch, ch[1:]))
    idx = var(-1) - var(1)                                       # Cauchy index of b/a on the real line
    # d arg p(iw) = pi*(n - 2k).  arg = arctan(im/re) (n even): index of im/re = -(n-2k); n odd: index of re/im = n-2k
    k = (n + idx) / F(2) if n % 2 == 0 else (n - idx) / F(2)
    assert k.denominator == 1
    return int(k), 0


def model(beta, r, d):
    n = len(r)
    R0 = sum(F(b) / F(q) for b, q in zip(beta, r))
    x = 1 / R0
    J = (1 - x) / (sum(1 / F(q) for q in r) + 1 / F(d))
    st = [J / F(q) for q in r] + [J / F(d)]                       # stages, z
    f = sum(F(b) * s for b, s in zip(beta, st))
    assert x * f == J and x + sum(st) == 1 and min(st) > 0 and 0 < x < 1
    rate = [F(q) for q in r] + [F(d)]
    # coordinates (x, I_1, ..., I_{n-1}, z); I_n is eliminated, unlike the author, who eliminates x
    full = [[F(0)] * (n + 2) for _ in range(n + 2)]               # x, I_1..I_n, z
    full[0][0] -= f; full[1][0] += f
    for q in range(n):
        full[0][q + 1] -= x * F(beta[q]); full[1][q + 1] += x * F(beta[q])
    for q in range(n + 1):
        full[q + 1][q + 1] -= rate[q]
        full[q + 2 if q < n else 0][q + 1] += rate[q]
    keep = [i for i in range(n + 2) if i != n]
    return R0, [[full[i][j] - full[i][n] for j in keep] for i in keep]


def run(beta, r, d=1):
    R0, A = model(beta, r, d)
    p = char(A)
    return R0, p, rhp(p)


if __name__ == "__main__":
    # self test of the counter on polynomials with known roots
    def frm(roots):
        p = [F(1)]
        for z in roots:
            fac = [F(-z), F(1)] if not isinstance(z, tuple) else [F(z[0]) ** 2 + F(z[1]) ** 2, F(-2 * z[0]), F(1)]
            p = [sum(p[i] * fac[k - i] for i in range(len(p)) if 0 <= k - i < len(fac)) for k in range(len(p) + len(fac) - 1)]
        return p
    for roots, want in (([-1, -2, -3], 0), ([1, -2, -3], 1), ([(F(1, 9), 5), -1, -2], 2), ([(-1, 5), (-2, 1)], 0),
                        ([(F(1, 1000), 3), (F(2), 1), -1], 4), ([(F(-1, 1000), 3), 4, -1, -7], 1)):
        got = rhp(frm(roots))[0]
        assert got == want, (roots, got)
    print("counter self test passed;  axis roots detected:", rhp(frm([(0, 2), -1]))[0] is None)
    e, g = F(1, 50000), F(1, 5000)
    rows = [("table 1", [321, 0, 0], [300, 1, 1], 2), ("table 2", [321, e, e], [300, 1, 1], 2),
            ("table 3", [110, 0, 0, 0], [100, 1, 1, 1], 2), ("table 4", [110, g, g, g], [100, 1, 1, 1], 2),
            ("K = 2 control", [321, 0], [300, 1], 0), ("K = 5", [110, 0, 0, 0, 0], [100, 1, 1, 1, 1], 2),
            ("K = 6", [110, 0, 0, 0, 0, 0], [100, 1, 1, 1, 1, 1], 2)]
    for name, b, r, want in rows:
        R0, p, k = run(b, r)
        assert k == (want, 0), (name, k)
        print(name, "R0 =", R0, float(R0), "| unstable roots, axis roots:", k, "| highest first:", [str(c) for c in p[::-1]])
    p = run([321, 0, 0], [300, 1, 1])[1]
    assert p[::-1] == [1, F(2724, 901), F(9066, 901), F(19864, 901), 21]
    print("polynomial printed in section 5: equal")
    import numpy as np
    for name, b, r, _ in rows[:4]:
        ev = np.roots([float(c) for c in run(b, r)[1][::-1]])
        print(name, "eigenvalue (float)", ev[ev.real.argmax()])

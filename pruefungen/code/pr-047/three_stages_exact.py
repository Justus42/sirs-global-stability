"""Three immunity stages, one city: independent exact check (standard library, fractions only).

Does not use any code of the pull request.  Methods differ on purpose: the characteristic polynomial comes from a
polynomial determinant of the full 5-variable system, right half-plane roots are counted by the Cauchy index of
p(i w) (Sturm chain, no Routh table), and one unstable eigenvalue is enclosed in an explicit rational disc.
"""
from fractions import Fraction as Q
from itertools import permutations


def trim(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def add(p, r, c=1):
    n = max(len(p), len(r))
    return trim([(p[i] if i < len(p) else 0) + c * (r[i] if i < len(r) else 0) for i in range(n)])


def mul(p, r):
    out = [Q(0)] * max(len(p) + len(r) - 1, 0)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i + j] += a * b
    return trim(out)


def rem(p, r):
    p = list(p)
    while len(p) >= len(r):
        c = p[-1] / r[-1]
        p = trim([a - (c * r[i - len(p) + len(r)] if i >= len(p) - len(r) else 0) for i, a in enumerate(p)][:-1])
    return p


def det_char(J):
    """det(lambda I - J) by the Leibniz formula over polynomials (lowest degree first)."""
    n, total = len(J), []
    for perm in permutations(range(n)):
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = [Q(sign)]
        for i, j in enumerate(perm):
            term = mul(term, trim([-Q(J[i][j]), Q(int(i == j))]))
        total = add(total, term)
    return total


def right_roots(p):
    """Number of roots with positive real part; None if a root lies on the imaginary axis."""
    n = len(p) - 1
    re = trim([c * (1 if k % 4 == 0 else -1) if k % 2 == 0 else Q(0) for k, c in enumerate(p)])
    im = trim([c * (1 if k % 4 == 1 else -1) if k % 2 == 1 else Q(0) for k, c in enumerate(p)])
    # total change of arg p(iw) over the real line is pi (n - 2 r)
    f0, f1 = (re, im) if n % 2 == 0 else (im, re)
    chain = [f0, f1]
    while chain[-1]:
        chain.append([-c for c in rem(chain[-2], chain[-1])])
    chain.pop()
    if len(chain[-1]) > 1:
        return None
    sgn = lambda f, at: (1 if f[-1] > 0 else -1) * (at if (len(f) - 1) % 2 else 1)
    var = lambda at: sum(sgn(a, at) != sgn(b, at) for a, b in zip(chain, chain[1:]))
    index = var(-1) - var(1)                      # Cauchy index of f1/f0 over the real line
    change = -index if n % 2 else index           # n even: arg = arctan(im/re), n odd: -arctan(re/im)
    change = -change                              # arctan jumps by -pi where the index counts +1
    r2 = n - change
    assert r2 % 2 == 0
    return r2 // 2


def city(beta, gamma, d):
    """Equilibrium, checked in the differential equations, and characteristic polynomial without the root 0."""
    beta, gamma, d = Q(beta), Q(gamma), [Q(e) for e in d]
    m = len(d)
    x = gamma / beta
    y = (1 - x) / (1 + gamma * sum(1 / e for e in d))
    z = [gamma * y / e for e in d]

    def field(s):
        x, y, z = s[0], s[1], s[2:]
        flow = [gamma * y] + [a * b for a, b in zip(d, z)]
        return [flow[-1] - beta * x * y, beta * x * y - gamma * y] + [flow[k] - flow[k + 1] for k in range(m)]

    s = [x, y] + z
    assert sum(s) == 1 and min(s) > 0 and not any(field(s))
    # exact Jacobian: the field is quadratic, so symmetric differences are exact
    J = [[None] * (m + 2) for _ in range(m + 2)]
    for j in range(m + 2):
        up, dn = list(s), list(s)
        up[j] += 1
        dn[j] -= 1
        for i, (a, b) in enumerate(zip(field(up), field(dn))):
            J[i][j] = (a - b) / 2
    p = det_char(J)
    assert p[0] == 0                              # conservation of the sum
    return s, p[1:]


def disc(p, re, im):
    """Radius^2 of a disc around re + i im that contains a root: deg * |p/p'|."""
    def ev(c):
        a, b = Q(0), Q(0)
        for k in reversed(c):
            a, b = a * re - b * im + k, a * im + b * re
        return a * a + b * b
    n = len(p) - 1
    return n * n * ev(p) / ev([k * c for k, c in enumerate(p)][1:])


def self_test():
    lin = lambda a: [Q(-a), Q(1)]
    quad = lambda a, b: [Q(a * a + b * b), Q(-2 * a), Q(1)]        # roots a +- ib
    cases = [([lin(-1), lin(-2), lin(-3)], 0), ([lin(1), lin(-2), lin(-3)], 1), ([quad(1, 2), quad(-1, 5)], 2),
             ([quad(-1, 2), quad(-3, 1), lin(4)], 1), ([quad(2, 3), quad(1, 7), lin(-1)], 4),
             ([quad(-2, 3), quad(-1, 7)], 0), ([quad(1, 3), lin(5), lin(6)], 4)]
    for fac, want in cases:
        p = [Q(1)]
        for f in fac:
            p = mul(p, f)
        assert right_roots(p) == want, (want, right_roots(p))
    assert right_roots(mul(quad(0, 2), quad(-1, 1))) is None


def newton(p, z):
    for _ in range(60):
        a = b = 0j
        for c in reversed(p):
            b = b * z + a
            a = a * z + float(c)
        z -= a / b
    return z


if __name__ == "__main__":
    self_test()
    print("root counter: self test passed (7 polynomials with known roots, 1 with imaginary roots)")
    s, p = city(152, 133, (1, 1, 1))
    print("beta=152 gamma=133 delta=1,1,1: equilibrium x,y,z =", ", ".join(map(str, s)))
    print("  400 * characteristic polynomial, highest first:", [str(400 * c) for c in reversed(p)])
    assert [400 * c for c in reversed(p)] == [400, 1219, 3784, 8038, 7600]
    a4, a3, a2, a1 = p[:4]
    H = a1 * a2 * a3 - a3**2 - a1**2 * a4
    assert H * 400**3 == -60230752
    print("  H * 400^3 =", H * 400**3)
    print("  eigenvalues with positive real part:", right_roots(p), " of the reflected polynomial (negative):",
          right_roots([c * (-1) ** k for k, c in enumerate(p)]))
    z = newton(p, 0.1 + 2.3j)
    re, im = Q(round(z.real * 10**9), 10**9), Q(round(z.imag * 10**9), 10**9)
    r2 = disc(p, re, im)
    assert r2 < Q(1, 10**14) and re > Q(1, 10**7)
    print("  an eigenvalue lies within 1e-7 of %.9f + %.9f i" % (re, im))

    # threshold: (3-u)/(1+u)^3 >= -1/108 for u = w^2 >= 0, equality only at u = 5
    left = add(mul(mul([Q(1), Q(1)], [Q(1), Q(1)]), [Q(1), Q(1)]), [Q(324), Q(-108)])
    assert left == mul(mul([Q(-5), Q(1)], [Q(-5), Q(1)]), [Q(13), Q(1)])
    print("Theta_3: (1+u)^3 + 108(3-u) = (u-5)^2 (u+13), so min Re P = -1/108 and Theta_3 = 324 exactly")
    # m = 4: Re P = 4(1-u)/(1+u)^4, minimum -27/512 at u = 5/3
    b = [Q(1), Q(1)]
    left = add(mul(mul(b, b), mul(b, b)), [Q(4 * 512, 27), Q(-4 * 512, 27)])
    sq = mul([Q(-5, 3), Q(1)], [Q(-5, 3), Q(1)])
    assert not rem(left, sq)
    quo, r = [Q(0)] * 3, left
    while len(r) >= 3:
        k, c = len(r) - 3, r[-1]
        quo[k] = c
        r = add(r, mul([Q(0)] * k + [c], sq), -1)
    assert not r and quo[2] > 0 and quo[1] ** 2 < 4 * quo[0] * quo[2]
    print("Theta_4 = 4 * 512/27 = 2048/27 = %.4f exactly" % (2048 / 27))

    for m, below, above in ((3, Q(323), Q(325)), (4, Q(75), Q(76))):
        for gT in (below, above):
            hits, axis = [], 0
            for k in range(1, 4001):
                r0 = 1 + Q(k, 5000)
                g = gT / m
                n = right_roots(city(g * r0, g, (1,) * m)[1]) if m == 3 or k % 4 == 0 else 0
                axis += n is None
                if n:
                    hits.append(r0)
            print(f"m={m} gamma*T={gT}: R0 = 1 + k/5000, k <= 4000: unstable at {len(hits)} values"
                  + (f", {float(hits[0]):.4f} to {float(hits[-1]):.4f}" if hits else "") + f", imaginary roots {axis}")

    # Theorem 3 (4): very unequal stages also have an unstable choice; Theorem 3 (1): below 324 none
    import random
    rng = random.Random(47)
    found = tried = 0
    for _ in range(40):
        d = [Q(rng.randint(1, 60), rng.randint(1, 60)) for _ in range(3)]
        T = sum(1 / e for e in d)
        tried += 1
        ok = False
        for e in range(2, 9):
            g = Q(10) ** e * 324 / T
            for k in range(-70, 30):
                r0 = 1 + Q(int(10**9 * 10 ** (k / 10)) + 1, 10**9)
                if right_roots(city(g * r0, g, d)[1]):
                    ok = True
                    break
            if ok:
                break
        found += ok
    print(f"random unequal stages: unstable gamma, beta found for {found} of {tried} triples")
    bad = 0
    for _ in range(4000):
        d = [Q(rng.randint(1, 60), rng.randint(1, 60)) for _ in range(3)]
        g = 324 / sum(1 / e for e in d) * Q(rng.randint(900, 999), 1000)
        r0 = 1 + Q(int(10**6 * 10 ** rng.uniform(-3, 1)) + 1, 10**6)
        bad += right_roots(city(g * r0, g, d)[1]) != 0
    print(f"random unequal stages with gamma*T between 291 and 324: {bad} unstable of 4000")

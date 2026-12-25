"""Reviewer's own check of the age-structured SIRS examples (pull request 262).

Rigorous: only Python integers and fractions are used, no floating point and no library.
A nonnegative number x is enclosed as lo <= x * 2^P <= hi with integers lo, hi (rounded outwards).

Method (different from the author's Arb matrix exponentials): for fixed J the cohort equation is
linear, v' = A v with nonnegative off-diagonal entries.  With q >= max |A_kk| the matrix I + A/q is
nonnegative and exp(A t) = exp(-q t) sum (q t)^k/k! (I + A/q)^k.  Every term is >= 0, so the
enclosure needs no subtraction.  The series is used for q t <= 1 and then squared.
"""
from fractions import Fraction as Q

P = 320
ONE = 1 << P


def iv(x):
    x = Q(x)
    assert x >= 0
    n = x.numerator << P
    return n // x.denominator, -(-n // x.denominator)


def mul(a, b):
    return (a[0] * b[0]) >> P, -((-a[1] * b[1]) >> P)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def matmul(A, B):
    n, m, l = len(A), len(B[0]), len(B)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            lo = sum(A[i][k][0] * B[k][j][0] for k in range(l))
            hi = sum(A[i][k][1] * B[k][j][1] for k in range(l))
            row.append((lo >> P, -((-hi) >> P)))
        out.append(row)
    return out


def exp_neg(x):
    """Enclosure of exp(-x), x >= 0 rational, through 1/exp(x/2^m) and squaring."""
    x = Q(x)
    m = 0
    while x > 1:
        x /= 2
        m += 1
    t = s = Q(1)
    for k in range(1, 90):
        t = t * x / k
        s += t
    # remainder of the series of exp(x), 0 <= x <= 1, after 90 terms is < 2 * next term
    up = s + 2 * t * x / 90
    r = (iv(1 / up)[0], iv(1 / s)[1])
    for _ in range(m):
        r = mul(r, r)
    return r


def expm(A, t):
    """Enclosure of exp(A t) for a rational matrix with nonnegative off-diagonal entries."""
    n = len(A)
    A = [[Q(x) for x in r] for r in A]
    t = Q(t)
    q = max(max(-A[k][k] for k in range(n)), Q(1))
    M = [[iv(A[i][j] / q + (i == j)) for j in range(n)] for i in range(n)]
    norm = max(sum(A[i][j] / q + (i == j) for j in range(n)) for i in range(n))  # row sum norm
    m, th = 0, q * t
    while th * max(norm, 1) > 1:
        th /= 2
        m += 1
    T = [[(ONE, ONE) if i == j else (0, 0) for j in range(n)] for i in range(n)]
    S = [r[:] for r in T]
    for k in range(1, 90):
        c = iv(th / k)
        T = [[mul(c, x) for x in r] for r in matmul(T, M)]
        S = [[add(x, y) for x, y in zip(r, u)] for r, u in zip(S, T)]
    # remaining terms: each entry <= sum_{k>=90} 1/k! < 2/90!
    f = 1
    for k in range(1, 91):
        f *= k
    tail = iv(Q(2, f))[1]
    e = exp_neg(th)
    R = [[mul(e, (x[0], x[1] + tail)) for x in r] for r in S]
    for _ in range(m):
        R = matmul(R, R)
    return R


def dec(x, n=12):
    """Decimal string of the midpoint; prints '?' when the enclosure is wider than 10^-n relative."""
    lo, hi = x
    if lo <= 0 or (hi - lo) * 10 ** n > lo:
        return "[%.6g, %.6g]" % (float(Q(lo, ONE)), float(Q(hi, ONE)))
    return "%.*g" % (n, float(Q(lo + hi, 2 * ONE)))


def lt(a, r):
    return Q(a[1], ONE) < r


def gt(a, r):
    return Q(a[0], ONE) > r


class Model:
    """phases: (length, b, g, w, mu, h0, h1); weight on a phase = h0 + h1 * (remaining length).

    State (s, i, r, X, Y): X = int i over the current phase, Y = int X, so int (rem. length) i = Y.
    s, i, r contain survival (death rate mu, constant on each phase).
    """

    def __init__(self, phases):
        self.ph = [tuple(Q(x) for x in p) for p in phases]

    def F(self, J):
        """Enclosure of int H i da for a rational J > 0."""
        J = Q(J)
        v = [(ONE, ONE), (0, 0), (0, 0)]
        tot = (0, 0)
        for L, b, g, w, mu, h0, h1 in self.ph:
            A = [[-J * b - mu, 0, w, 0, 0], [J * b, -g - mu, 0, 0, 0], [0, g, -w - mu, 0, 0],
                 [0, 1, 0, 0, 0], [0, 0, 0, 1, 0]]
            y = matmul(expm(A, L), [[x] for x in v] + [[(0, 0)], [(0, 0)]])
            v = [y[k][0] for k in range(3)]
            tot = add(tot, add(mul(iv(h0), y[3][0]), mul(iv(h1), y[4][0])))
        return tot

    def slope0(self):
        """Enclosure of lim F(J)/J for J -> 0: i' = b n - (g+mu) i, n' = -mu n."""
        v = [(ONE, ONE), (0, 0)]
        tot = (0, 0)
        for L, b, g, w, mu, h0, h1 in self.ph:
            A = [[-mu, 0, 0, 0], [b, -g - mu, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]
            y = matmul(expm(A, L), [[x] for x in v] + [[(0, 0)], [(0, 0)]])
            v = [y[0][0], y[1][0]]
            tot = add(tot, add(mul(iv(h0), y[2][0]), mul(iv(h1), y[3][0])))
        return tot


def sign(M, J, rhs, tail=0):
    """Proved sign of F(J) - rhs(J), F known up to an extra amount in [0, tail]; 0 if undecided."""
    f = M.F(J)
    r = rhs(Q(J))
    if Q(f[0], ONE) > r:
        return 1
    if Q(f[1], ONE) + tail < r:
        return -1
    return 0


def roots(M, pts, rhs, digits=10, tail=0):
    """Proved signs at pts, then bisection of every sign change."""
    s = [sign(M, p, rhs, tail) for p in pts]
    print("   signs at", [str(p) for p in pts], ":", "".join("-?+"[x + 1] for x in s))
    ok = all(a * b == -1 for a, b in zip(s, s[1:]))
    out = []
    for a, b, sa, sb in zip(pts, pts[1:], s, s[1:]):
        if sa * sb != -1:
            continue
        a, b = Q(a), Q(b)
        while (b - a) * 10 ** digits > a:
            m = (a + b) / 2
            m = Q(round(m * 10 ** 16), 10 ** 16)
            sm = sign(M, m, rhs, tail)
            if sm == 0:
                break
            a, b = (m, b) if sm == sa else (a, m)
        out.append((a, b))
        print("   equilibrium in [%.10g, %.10g]" % (float(a), float(b)))
    return ok, out


def profile(J, phases, last, length, cells):
    """min lower bound and max upper bound of i(a;J)/J over the last phase (w = 0 or any w there).

    On a cell of length d: i(a) >= exp(-g d) i_k and i(a) <= i_k + J b d * max s, max s <= s_k + w d.
    """
    J = Q(J)
    A = lambda b, g, w: [[-J * b, 0, w], [J * b, -g, 0], [0, g, -w]]
    v = [[(ONE, ONE)], [(0, 0)], [(0, 0)]]
    for L, b, g, w in phases:
        v = matmul(expm(A(Q(b), Q(g), Q(w)), L), v)
    b, g, w = (Q(x) for x in last)
    d = Q(length) / cells
    E, sh = expm(A(b, g, w), d), exp_neg(g * d)
    lows, highs = [], []
    for _ in range(cells):
        s, i = v[0][0], v[1][0]
        lows.append(Q(mul(sh, i)[0], ONE) / J)
        highs.append(Q(i[1], ONE) / J + b * d * (Q(s[1], ONE) + w * d))
        v = matmul(E, v)
    return lows, highs


FAILED = []


def report(name, ok):
    print(("PROVED  " if ok else "FAILED  ") + name, flush=True)
    if not ok:
        FAILED.append(name)


def main():
    print("== control: closed cases ==")
    # one phase, w = 0, b = g = 1, mu = 0, J = 2: i(1) = 2 (e^-1 - e^-2)
    y = expm([[-2, 0, 0], [2, -1, 0], [0, 1, 0]], 1)
    e1, e2 = exp_neg(1), exp_neg(2)
    lo, hi = 2 * (e1[0] - e2[1]), 2 * (e1[1] - e2[0])
    report("exp(A) agrees with the closed formula", y[1][0][0] <= hi and lo <= y[1][0][1] and y[1][0][1] - y[1][0][0] < ONE >> 200)
    one = Model([(100, 1, 1, 1, 0, Q(1, 50), 0)])   # constant rates: exactly one endemic equilibrium
    s = [sign(one, p, lambda J: J) for p in (Q(1, 100), Q(1, 10), Q(3, 1), Q(100))]
    report("constant rates: only one sign change " + str(s), s == sorted(s, reverse=True) and s[0] == 1 and s[-1] == -1)

    print("== lemma of section 4, pointwise for every age in [24, 27] ==")
    ph = [(20, 1, 10, 0), (1, 2000, 0, 0), (1, 1, 0, 10), (2, 1, 10, 0)]
    for J, rel, B in (("1/10000", ">", "0.08"), ("1/400", "<", "0.0058"), ("1/5", ">", "0.03"), ("8", "<", "0.0058")):
        lo, hi = profile(J, ph, (1, 10, 0), 3, 3000)
        ok = min(lo) > Q(B) if rel == ">" else max(hi) < Q(B)
        report(f"A(a; {J}) {rel} {B}   (enclosed in [{float(min(lo)):.4g}, {float(max(hi)):.4g}])", ok)

    print("== example 1: Okuwa, Inaba, Kuniya 2019, vital data of section 5, I = 100 ==")
    simple = [(20, 1, 10, 0, 0, 0, 0), (1, 2000, 0, 0, 0, 0, 0), (1, 1, 0, 10, 0, 0, 0), (2, 1, 10, 0, 0, 0, 0)]
    # weight beta2 N = 200/3 * (27 - a)/3 on [24, 27]
    M = Model(simple + [(3, 1, 10, 0, 0, 0, Q(200, 9))])
    r0 = M.slope0()
    print("   R0 =", dec(r0))
    report("R0 > 1", gt(r0, 1))
    ok, _ = roots(M, [Q(1, 10000), Q(1, 400), Q(1, 5), Q(8)], lambda J: J)
    report("at least three endemic equilibria", ok)

    print("== example 1 with mosquitoes: fully explicit data for Djaoue et al. (my choice) ==")
    # mu_h = 1/100 at all ages, delta = 0, beta_v = b, r1 = g, r2 = w (values of the last phase after 27),
    # Lambda_h = 100, beta_h = 2/5 on [24, 27] else 0, Lambda_v = 100, mu_v = 10, so V = 10
    mu = Q(1, 100)
    M = Model([(L, b, g, w, mu, h, 0) for (L, b, g, w, _, _, _), h in zip(simple + [(3, 1, 10, 0, 0, 0, 0)], (0, 0, 0, 0, 40))])
    V, muv = 10, 10
    r2 = mul(M.slope0(), iv(Q(V, muv)))
    print("   R0^2 =", dec(r2), "(square of the R0 of the paper)")
    report("R0 > 1", gt(r2, 1))
    ok, _ = roots(M, [Q(1, 10000), Q(1, 400), Q(1, 5), Q(8)], lambda J: muv * J / (V - J))
    report("at least three endemic equilibria", ok)

    print("== five-stage example, section 7 ==")
    e = Q(1, 1000)
    base = [(2, 1, 1, e, mu, Q(1, 10 ** 5), 0), (Q(3, 10), e, e, 30, mu, Q(1, 10 ** 5), 0), (Q(3, 10), e, 30, e, mu, Q(1, 10 ** 5), 0),
            (1, Q(1, 100), Q(1, 2), e, mu, 1, 0), (3, e, Q(1, 2), e, mu, Q(1, 10 ** 5), 0)]
    kap, V, muv = Q(31134, 10000), 2000, 20
    pts = [Q(1, 100), Q(1), Q(10), Q(1000)]
    rhs = lambda J: muv * J / (kap * (V - J))
    M = Model(base)
    r2 = mul(M.slope0(), iv(kap * V / muv))
    print("   no transmission after 6.6: R0^2 =", dec(r2))
    report("R0 > 1", gt(r2, 1))
    ok, _ = roots(M, pts, rhs)
    report("mosquitoes, no transmission after 6.6: at least three endemic equilibria", ok)
    # last stage forever: 10000 more time units, the rest is at most h e^(-mu a)/mu
    M = Model(base + [(10000, e, Q(1, 2), e, mu, Q(1, 10 ** 5), 0)])
    tail = Q(exp_neg(100)[1], ONE) / 1000
    ok, _ = roots(M, pts, rhs, tail=tail)
    report("mosquitoes, last stage forever: at least three endemic equilibria", ok)
    M = Model(base)
    for k in (305, 310, 320):
        r0 = mul(M.slope0(), iv(k))
        print(f"   no mosquitoes, kappa = {k}: R0 (without tail) =", dec(r0, 8))
        # ages 6.6 to 7 with any further death: extra weight in [0, 0.4e-5]
        ok, _ = roots(M, pts, lambda J: J / k, tail=Q(4, 10 ** 6))
        report(f"no mosquitoes, kappa = {k}: R0 > 1 and at least three endemic equilibria", ok and gt(r0, 1))

    print("== section 6: g = 1 and w = 1/100 at every age ==")
    ph = [(10, Q(3, 100), 1, Q(1, 100)), (Q(1, 10), 100, 1, Q(1, 100)), (18, Q(1, 10000), 1, Q(1, 100))]
    pr = {J: profile(J, ph, (Q(1, 10000), 1, Q(1, 100)), 1, 1000) for J in ("1/100000", "1", "10", "1000000")}
    report("A(a;10) > 1.02 A(a;1) for every age", all(x > Q(102, 100) * y for x, y in zip(pr["10"][0], pr["1"][1])))
    report("A(a;1/100000) > A(a;10) for every age", all(x > y for x, y in zip(pr["1/100000"][0], pr["10"][1])))
    report("A(a;1000000) < A(a;1) for every age", all(x < y for x, y in zip(pr["1000000"][1], pr["1"][0])))
    print("ALL PROVED" if not FAILED else "FAILED: " + "; ".join(FAILED))


if __name__ == "__main__":
    main()

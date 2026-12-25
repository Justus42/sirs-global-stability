"""Independent check for PR 275 with error bounds.  Integers only, no libraries.

A number is an interval (lo, hi) of integers in units of 2^-B; every operation rounds outwards.
Written from the model equations, not from the programs of the pull request.
Usage: python3 strict.py          (static part: windows, contraction, equilibria, margins)
       python3 strict.py D T n    (70 % less transmission for D years, T years, n cells a year)
"""
import sys
from functools import lru_cache

B = 100
ONE = 1 << B


def rat(p, q=1):
    return (p * ONE // q, -(-p * ONE // q))


def add(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))


def neg(x):
    return (-x[1], -x[0])


def sub(x, y):
    return (x[0] - y[1], x[1] - y[0])


def mul(x, y):
    c = [a * b for a in x for b in y]
    return (min(c) >> B, -(-max(c) >> B))


def mag(x):
    """Upper bound of |x| as an interval [0, .]."""
    return (0, max(abs(x[0]), abs(x[1])))


def hull(x, y):
    return (min(x[0], y[0]), max(x[1], y[1]))


G = 60                       # guard bits inside exp
W = B + G


@lru_cache(maxsize=200000)
def _exp_neg(n):
    """(lo, hi) for exp(-n/2^B), integer n >= 0: Taylor on y = n/2^k <= 1/64, then k squarings."""
    k = max(0, n.bit_length() - (B - 6))
    y = (n << G) >> k                       # rounded down by < 1 unit of 2^-W
    term, total, j = 1 << W, 1 << W, 0
    while term:
        j += 1
        term = (term * y >> W) // j
        total += -term if j % 2 else term
    # each term is off by < 3 units and the cut tail is < 1 unit; y itself by < 1 unit
    lo, hi = total - 4 * j - 4, total + 4 * j + 4
    for _ in range(k):
        lo, hi = lo * lo >> W, -(-hi * hi >> W)
    return max(lo >> G, 0), min(-(-hi >> G), ONE)


def en(x):
    """exp(-x) for an interval x >= 0."""
    assert x[0] >= 0
    return (_exp_neg(x[1])[0], _exp_neg(x[0])[1])


I1 = rat(1)
C0, C = rat(1, 40), rat(4)
EPS = en(rat(8))
SIG = mul(sub(I1, EPS), sub(I1, EPS))


def P_box(x, y):
    """Infected in stage 4; the exact range uses monotonicity in each variable separately."""
    out = None
    for a in x:
        for b in y:
            u, e = en((a, a)), en((b, b))
            v = add(mul(EPS, sub(I1, u)), mul(u, sub(I1, e)))
            out = v if out is None else hull(out, v)
    return out


def S_box(x, y):
    """Susceptible after stage 4 (separately monotone in x and y, so corners suffice)."""
    out = None
    for a in x:
        for b in y:
            u, e = en((a, a)), en((b, b))
            v = add(mul(u, e), mul(SIG, sub(I1, u)))
            out = v if out is None else hull(out, v)
    return out


def Q_box(x, y, z):
    return add(mul(EPS, P_box(x, y)), mul(S_box(x, y), sub(I1, en(z))))


def slopes(x, y, z):
    """Upper bounds of sum |dP| and sum |dQ| for |dx|,|dz| <= 1, |dy| <= 400."""
    u, e, v = en(x), en(y), en(z)
    K = rat(400)
    ue = mul(u, e)
    Px = neg(mul(u, sub(sub(I1, EPS), e)))
    Sx = mul(u, sub(SIG, e))
    w = sub(I1, v)
    dP = add(mag(Px), mul(K, ue))
    Qx = add(mul(EPS, Px), mul(Sx, w))
    Qy = mul(ue, sub(EPS, w))
    dQ = add(mag(Qx), mul(K, mag(Qy)), mag(mul(S_box(x, y), v)))
    return dP[1], dQ[1]


def f(i):
    return i / ONE


def cuts(L, U, m):
    return [(L + (U - L) * k // m, L + (U - L) * (k + 1) // m) for k in range(m)]


def window(name, L, U, m=12):
    x = z = (rat(*L)[0], rat(*U)[1])
    y = (400 * x[0], 400 * x[1])
    P, Q = P_box(x, y), Q_box(x, y, z)
    V = add(mul(C0, P), mul(C, Q))
    ycut = cuts(y[0], min(y[1], y[0] + 20 * ONE), m) + [(y[0] + 20 * ONE, y[1])] * (y[1] > y[0] + 20 * ONE)
    qp = qq = 0
    for a in cuts(*x, m):
        for b in ycut:
            for c in cuts(*z, m):
                p, q = slopes(a, b, c)
                qp, qq = max(qp, p), max(qq, q)
    q = add(mul(C0, (0, qp)), mul(C, (0, qq)))[1]
    print(f"window {name}: V in [{f(V[0]):.6f}, {f(V[1]):.6f}], stays inside: {V[0] > x[0] and V[1] < x[1]}, factor q <= {f(q):.4f}")
    return V, q


def G_(J):
    y = (400 * J[0], 400 * J[1])
    return add(mul(C0, P_box(J, y)), mul(C, Q_box(J, y, J)))


def dG(J):
    y = (400 * J[0], 400 * J[1])
    u, e = en(J), en(y)
    K = rat(400)
    w = sub(I1, u)
    dP = add(neg(mul(u, sub(sub(I1, EPS), e))), mul(K, mul(u, e)))
    dS = sub(mul(u, sub(SIG, e)), mul(K, mul(u, e)))
    return add(mul(C0, dP), mul(C, add(mul(EPS, dP), mul(dS, w), mul(S_box(J, y), u))))


def equilibria():
    # (0, 1/1000]: P >= u (1-e) >= e^-J * 400 J e^(-400 J), so G/J >= 10 e^(-401 J)
    top = rat(1, 1000)[1]
    first = 10 * en((401 * top, 401 * top))[0]
    print(f"(0, 1/1000]: G(J)/J >= {f(first):.3f} > 1: {first > ONE}")
    assert first > ONE
    # [1/1000, 5]: split until G(J)-J has a sign or a monotone sign
    stack, pieces = [(rat(1, 1000)[0], rat(5)[1])], []
    while stack:
        a, b = stack.pop()
        g = sub(G_((a, b)), (a, b))
        if g[0] > 0 or g[1] < 0:
            pieces.append((a, b, "+" if g[0] > 0 else "-"))
            continue
        d = sub(dG((a, b)), I1)
        if d[0] > 0 or d[1] < 0:
            pieces.append((a, b, "up" if d[0] > 0 else "down"))
            continue
        assert b - a > ONE >> 40
        m = (a + b) // 2
        stack += [(m, b), (a, m)]
    pieces.sort()
    roots, last = [], None
    print(f"[1/1000, 5]: {len(pieces)} pieces, each with a sign or monotone")
    merged = []
    for a, b, k in pieces:
        if merged and merged[-1][2] == k and k in ("up", "down"):
            merged[-1][1] = b
        else:
            merged.append([a, b, k])
    for a, b, k in merged:
        if k in "+-":
            continue
        ga, gb = sub(G_((a, a)), (a, a)), sub(G_((b, b)), (b, b))
        assert (ga[0] > 0 or ga[1] < 0) and (gb[0] > 0 or gb[1] < 0)
        if (ga[0] > 0) != (gb[0] > 0):
            up = gb[0] > 0
            for _ in range(85):
                m = (a + b) // 2
                g = sub(G_((m, m)), (m, m))
                if g[0] > 0:
                    a, b = (a, m) if up else (m, b)
                elif g[1] < 0:
                    a, b = (m, b) if up else (a, m)
                else:
                    break
            roots.append((a, b))
    print(f"V <= {f(add(C0, C)[1]):.3f} < 5, so no equilibrium above 5. Number of equilibria: {len(roots)}")
    for r in roots:
        d = dG(r)
        print(f"  J in [{f(r[0]):.15f}, {f(r[1]):.15f}], G'(J) in [{f(d[0]):.9f}, {f(d[1]):.9f}]")
    z = (0, 0)
    d = dG(z)
    print(f"R0 = G'(0) in [{f(d[0]):.10f}, {f(d[1]):.10f}]")
    return roots


def extras(extra, gap):
    """Bounds quoted in the text, and: exactly three equilibria also in Theorems 3 and 4."""
    def d1(p, q):                              # the lower bound for G'-1 used on [1/5, 9/5]
        u = en(rat(p, q))
        return sub(sub(mul(rat(8), mul(SIG, mul(u, sub(I1, u)))), I1), mul(add(C0, mul(C, EPS)), u))[0]
    def up(p, q):                              # the upper bound for G-J used on [1/20, 1/5]
        J = rat(p, q)
        return add(C0, mul(C, EPS), mul(C, mul(J, J)), neg(J), rat(1, 10**8))[1]
    def low(p, q):
        a = sub(I1, en(rat(p, q)))
        return mul(C, mul(SIG, mul(a, a)))[0]
    r0 = 50 * mul(C0, mul(en(rat(1, 50)), sub(I1, en(rat(8)))))[0]
    dmin, umax = min(d1(1, 5), d1(9, 5)) - rat(1, 10**6)[1], max(up(1, 20), up(1, 5))
    a, b = low(9, 5), low(27, 10)
    text = r0 > rat(122, 100)[1] and umax < rat(-13, 1000)[0] and dmin > rat(9, 100)[1] and a > rat(278, 100)[1] and b > rat(347, 100)[1]
    print(f"text bounds 1.22 / -0.013 / 0.09 / 2.78 / 3.47: {f(r0):.4f} {f(umax):.5f} {f(dmin):.4f} {f(a):.4f} {f(b):.4f}: {text}")
    # Theorem 3: |G~' - G'| <= extra on (0,5], G~(0) = G(0) = 0, |G~ - G| <= gap
    e3 = r0 - extra > ONE and umax + gap < 0 and dmin - extra > 0 and a - gap > rat(27, 10)[1] and b - gap > rat(3)[1]
    # Theorem 4, M >= 1000: roots of G(J) = F(J) = J/(1-J/M); F >= J, F/J <= 1/(1-J/M), F' = (1-J/M)^-2
    e4 = r0 > rat(50000, 49999)[1] and umax < 0 and dmin + ONE > rat(1003613, 10**6)[1] and a > rat(2708, 1000)[1] and b > rat(301, 100)[1]
    print(f"exactly three equilibria also under Theorem 3: {e3}, under Theorem 4: {e4}")
    assert text and e3 and e4


def static():
    VA, qA = window("A = [1/50, 1/20]", (1, 50), (1, 20))
    VB, qB = window("B = [3, 5]", (3,), (5,))
    ok = VA[0] > rat(237, 10**4)[1] and VA[1] < rat(365, 10**4)[0] and VB[0] > rat(36, 10)[1] and VB[1] <= rat(4025, 1000)[1]
    ok &= qA < rat(46, 100)[0] and qB < rat(41, 100)[0]
    print("numbers of Lemma 1 and 2 confirmed:", ok)
    roots = equilibria()
    assert len(roots) == 3
    lo, _, hi = roots
    print("Theorem 2 with the text's q:")
    for nm, J, L, U, rho, q in (("low", lo, rat(1, 50), rat(1, 20), rat(1, 250), 46), ("high", hi, rat(3), rat(5), rat(2, 5), 41)):
        r = rho[1] * 100 // (100 - q) + 1
        good = r < J[0] - L[1] and r < U[0] - J[1]
        ok &= good
        print(f"  {nm}: rho/(1-q) = {f(r):.5f}, distance to the edges {f(J[0]-L[1]):.5f} and {f(U[0]-J[1]):.5f}: {good}")
    h = rat(1, 10**5)
    gap = add(mul(add(C0, C), h), h)[1]
    extra = add(mul(add(C0, C), mul(rat(1 + 3 * 402), h)), mul(add(rat(402), h), h))[1]
    t3 = VA[0] - gap > rat(1, 50)[1] and VA[1] + gap < rat(1, 20)[0] and VB[0] - gap > rat(3)[1] and VB[1] + gap < rat(5)[0]
    t3 &= max(qA, qB) + extra < rat(52, 100)[0]
    early = mul(C, mul(SIG, mul(sub(I1, en(rat(3))), sub(I1, en(rat(1, 50))))))[0]
    print(f"Theorem 3: V moves by <= {f(gap):.2e}, q by <= {f(extra):.4f}: {t3}")
    print(f"Theorem 5: early phase V >= {f(early):.5f} > 1/20: {early > rat(1, 20)[1]}; also with the rates of Theorem 3: {early - gap > rat(1, 20)[1]}")
    t4 = VA[0] * 49999 // 50000 > rat(1, 50)[1] and VB[0] * 997 // 1000 > rat(3)[1]
    print(f"Theorem 4: lower edges for M = 1000: {t4}")
    extras(extra, gap)
    print("ALL OK" if ok and t3 and t4 and early - gap > rat(1, 20)[1] else "FAILED")


# ---- time-dependent enclosure -------------------------------------------------------------
class Cells:
    """Bounds of a function on cells of length 1/n, with prefix sums of the bounds."""

    def __init__(self, first):
        self.a = first
        self.v, self.p = [], [(0, 0)]

    def append(self, x):
        self.v.append(x)
        self.p.append((self.p[-1][0] + x[0], self.p[-1][1] + x[1]))

    def set_last(self, x):
        self.v.pop(); self.p.pop(); self.append(x)

    def mean(self, m, w):
        """Mean over [s, s+w cells] for every s in cell m (absolute cell number)."""
        i = m - self.a
        inner = (self.p[i + w][0] - self.p[i + 1][0], self.p[i + w][1] - self.p[i + 1][1])
        e = hull(self.v[i], self.v[i + w])        # the two end pieces add up to one cell
        return ((inner[0] + e[0]) // w, -(-(inner[1] + e[1]) // w))


def dynamic(D, T, n, num=3, den=10):
    J = Cells(-80 * n)
    start = (3825448964219007 * ONE // 10**15, 3825448964219008 * ONE // 10**15 + 1)
    g = sub(G_((start[0], start[0])), (start[0], start[0])), sub(G_((start[1], start[1])), (start[1], start[1]))
    assert g[0][0] > 0 > g[1][1]                  # the start encloses the high equilibrium
    for _ in range(80 * n):
        J.append(start)

    def cohort(m, full):
        x, y = J.mean(m, 20 * n), J.mean(m + 21 * n, n)
        y = (400 * y[0], 400 * y[1])
        return Q_box(x, y, J.mean(m + 24 * n, 20 * n)) if full else P_box(x, y)

    P, Q = Cells(-23 * n - 1), Cells(-70 * n - 1)
    for m in range(-23 * n - 1, -22 * n):
        P.append(cohort(m, False))
    for m in range(-70 * n - 1, -44 * n):
        Q.append(cohort(m, True))
    run = {"LOW": 0, "HIGH": 0}
    A = (rat(1, 50)[1], rat(1, 20)[0]), (rat(3)[1], rat(5)[0])
    proved = None
    print(f"transmission {num}/{den} for {D} years, {n} cells a year")
    for k in range(T * n):
        J.append((0, rat(5)[1]))                  # V < 4.025 always
        P.append((0, ONE)); Q.append((0, ONE))
        for _ in range(3):
            P.set_last(cohort(k - 22 * n, False))
            Q.set_last(cohort(k - 44 * n, True))
            V = add(mul(C0, P.mean(k - 23 * n, n)), mul(C, Q.mean(k - 70 * n, 26 * n)))
            if k < D * n:
                V = (V[0] * num // den, -(-V[1] * num // den))
            old = J.v[-1]
            J.set_last((max(old[0], V[0]), min(old[1], V[1])))
        c = J.v[-1]
        assert c[0] <= c[1]
        if k % (20 * n) == 0:
            print(f"  year {k//n:4d}: J in [{f(c[0]):.6f}, {f(c[1]):.6f}]")
        if k >= D * n and not proved:
            for (nm, (a, b)) in zip(run, A):
                run[nm] = run[nm] + 1 if a <= c[0] and c[1] <= b else 0
                if run[nm] == 70 * n:
                    proved = f"{nm} from year {(k+1)/n-70:.2f} on (a full lifetime inside the window)"
    print("  PROVED:" if proved else "  NOT DECIDED", proved or "")


if __name__ == "__main__":
    if len(sys.argv) == 4:
        dynamic(*map(int, sys.argv[1:]))
    else:
        static()

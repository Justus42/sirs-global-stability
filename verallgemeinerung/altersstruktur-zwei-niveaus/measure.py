"""Rigorous enclosure of the pressure J(t) under a temporary, fixed-percentage reduction.

Model: ages 0-70, stages as in BEWEIS.md, H uniform on (22,23) and (44,70).
Before t = 0 the system sits in the high equilibrium.  For 0 <= t < D the pressure is
J = theta*V, afterwards J = V.  V depends only on past pressures through

    V(t) = c0 * mean_{tau in (t-23, t-22)} P(x,y) + c * mean_{tau in (t-70, t-44)} Q(x,y,z),
    x = mean of J on (tau, tau+20),  y = 400 * mean of J on (tau+21, tau+22),
    z = mean of J on (tau+24, tau+44)      (tau = time of birth).

Time is cut into cells of 1/n year.  On every cell J is enclosed by [lo, hi], stored as
integers in units of 2^-80 rounded outwards, so all sums are exact.  Exponentials are Arb
balls.  A window whose ends lie inside cells m and m+w covers the cells m+1..m+w-1 fully
and a convex mixture of cells m and m+w, which gives the min/max formula in `window`.

Output: the first full lifetime after D during which J is proved to stay in the low window
[1/50, 1/20] or in the high window [3, 5].  Theorem 1 of BEWEIS.md then gives convergence.
"""
import sys
from flint import arb, fmpz, ctx

ctx.prec = 160
BITS = 80
ONE = 1 << BITS
EPS = arb(-8).exp()
SIG = (1 - EPS) ** 2
JHIGH = ("3.825448964219007", "3.825448964219008")  # encloses J_high, see equilibria.py


def lo_int(x):
    v = (x * ONE).lower().floor().unique_fmpz()   # lower() is exact, floor of an exact ball
    assert v is not None
    return int(v)


def hi_int(x):
    return -lo_int(-x)


def ball(i):
    return arb(fmpz(i)) / ONE


def eneg(i, scale=1):
    return (-ball(i) * scale).exp()


def P_range(xl, xh, yl, yh):
    """P = eps + e^-x (1 - eps - e^-y): increasing in y, monotone in x for fixed y."""
    fl, fh = 1 - EPS - eneg(yl, 400), 1 - EPS - eneg(yh, 400)
    ul, uh = eneg(xh), eneg(xl)
    lo = min(lo_int(EPS + ul * fl), lo_int(EPS + uh * fl))
    hi = max(hi_int(EPS + ul * fh), hi_int(EPS + uh * fh))
    return max(lo, 0), min(hi, ONE)


def S_range(xl, xh, yl, yh):
    """s4 = sigma - e^-x (sigma - e^-y): decreasing in y, monotone in x for fixed y."""
    fl, fh = SIG - eneg(yl, 400), SIG - eneg(yh, 400)
    ul, uh = eneg(xh), eneg(xl)
    lo = min(lo_int(SIG - ul * fh), lo_int(SIG - uh * fh))
    hi = max(hi_int(SIG - ul * fl), hi_int(SIG - uh * fl))
    return max(lo, 0), min(hi, ONE)


class Track:
    """Cell enclosures of a function, with exact prefix sums."""

    def __init__(self):
        self.lo, self.hi, self.sl, self.sh = [], [], [0], [0]

    def push(self, l, h):
        self.lo.append(l); self.hi.append(h)
        self.sl.append(self.sl[-1] + l); self.sh.append(self.sh[-1] + h)

    def pop(self):
        self.lo.pop(); self.hi.pop(); self.sl.pop(); self.sh.pop()

    def window(self, m, w):
        """Mean over (t, t + w cells) for any t in cell m."""
        l = self.sl[m + w] - self.sl[m + 1] + min(self.lo[m], self.lo[m + w])
        h = self.sh[m + w] - self.sh[m + 1] + max(self.hi[m], self.hi[m + w])
        return l // w, -((-h) // w)


def run(theta, D, T, n):
    """theta = (p, q) means the fraction p/q of transmission is left."""
    off = 140 * n                       # history of 140 years in equilibrium
    J, P, Q = Track(), Track(), Track()
    a, b = lo_int(arb(JHIGH[0])), hi_int(arb(JHIGH[1]))
    for _ in range(off):
        J.push(a, b)

    def fP(m):
        x, y = J.window(m, 20 * n), J.window(m + 21 * n, n)
        return P_range(*x, *y)

    def fQ(m):
        x, y, z = J.window(m, 20 * n), J.window(m + 21 * n, n), J.window(m + 24 * n, 20 * n)
        p, s = P_range(*x, *y), S_range(*x, *y)
        lo = lo_int(EPS * ball(p[0]) + ball(s[0]) * (1 - eneg(z[0])))
        hi = hi_int(EPS * ball(p[1]) + ball(s[1]) * (1 - eneg(z[1])))
        return max(lo, 0), min(hi, ONE)

    # P, Q for births in the cells whose windows lie completely in the past
    pe, qe = fP(0), fQ(0)
    for m in range(off - 22 * n):
        P.push(*pe)
    for m in range(off - 44 * n):
        Q.push(*qe)
    p, q = theta
    for k in range(T * n):
        c = off + k
        cur = (0, 5 * ONE)
        for it in range(3):             # the current cell enters with tiny weight
            J.push(*cur)
            P.push(*fP(c - 22 * n)); Q.push(*fQ(c - 44 * n))
            vp, vq = P.window(c - 23 * n, n), Q.window(c - 70 * n, 26 * n)
            vl = vp[0] // 40 + 4 * vq[0]
            vh = -((-vp[1]) // 40) + 4 * vq[1]
            if k < D * n:
                vl, vh = vl * p // q, -((-vh * p) // q)
            cur = (max(cur[0], vl), min(cur[1], vh))
            assert cur[0] <= cur[1]
            if it < 2:
                J.pop(); P.pop(); Q.pop()
            else:
                J.pop(); J.push(*cur)
    return J.lo[off:], J.hi[off:]


def report(theta, D, T, n):
    lo, hi = run(theta, D, T, n)
    f = lambda i: i / ONE
    print(f"transmission left {theta[0]}/{theta[1]} for {D} years, cells of 1/{n} year")
    for t in range(0, T, 20):
        print(f"  year {t:4d}: J in [{f(lo[t*n]):.6f}, {f(hi[t*n]):.6f}]")
    for name, A, B in (("LOW [1/50,1/20]", ONE // 50 + 1, ONE // 20), ("HIGH [3,5]", 3 * ONE, 5 * ONE)):
        good = 0
        for c in range(D * n, T * n):
            good = good + 1 if lo[c] >= A and hi[c] <= B else 0
            if good == 70 * n:
                print(f"  PROVED: J stays in {name} from year {(c+1)/n-70:.2f} to {(c+1)/n:.2f}, hence forever")
                return True
    print("  nothing proved")
    return False


if __name__ == "__main__":
    n = int(sys.argv[1]); D = int(sys.argv[2]); T = int(sys.argv[3])
    ok = report((3, 10), D, T, n)
    raise SystemExit(not ok)

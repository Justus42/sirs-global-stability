"""Rigorous root counts (ball arithmetic, python-flint) for the characteristic function

    chi(z) = Ghat(z) - (F/R0) * lamhat(z) * M(z),      G(a) = E exp(-F int_0^a gamma),
    M(z) = E int_0^oo gamma(u) int_0^oo exp(-z v) G_gamma(u+v) dv du

of the endemic equilibrium of the model of Forien, Pang, Pardoux and Zotsa-Ngoufack (derivation: BEWEIS.md, section 2).

Example A: infectivity 2 on [0,1), then immune until age 6, then fully susceptible, R0 = 2.
Example B: infectivity c exp(-t) while t < eta, eta = 10 + Exp(1), susceptibility Gamma((t-eta)/8) with the polynomial
           step Gamma(x) = 10x^3 - 15x^4 + 6x^5 on [0,1], R0 = 2.

Example C: example A with a weak tail of infectivity up to age 6, see main.
Example D: infectious for an Exp(1) time, then immune for exactly 10, R0 = 2.

Zeros in a rectangle are counted with the argument principle. Each boundary piece is enclosed by a ball that does not
contain 0, so the change of argument along the piece is known exactly up to rounding that is also enclosed."""
from flint import arb, acb, fmpq, arb_poly, acb_poly, ctx
from math import comb
import math
import multiprocessing

ctx.prec = 450
NT = 520                       # terms of the power series in s = b z, used for |s| <= 114


def q(a, b=1):
    return arb(fmpq(a, b))


def mag(z):
    return arb(z.abs_upper() if isinstance(z, acb) else abs(z).upper())


class Entire:
    """int_0^1 w(X) exp(-s X) dX, given the moments mom[n] = int w X^n and a bound W for int |w|"""
    def __init__(self, mom, W):
        f = arb(1); c = []
        for n in range(NT + 1):
            if n: f = f * n
            c.append(mom[n] / f * (-1) ** n)
        self.p, self.W, self.f = acb_poly(c), W, f

    def mid(self, s):
        """value for an (almost) exact s"""
        r = mag(s)
        tail = self.W * r ** (NT + 1) / (self.f * (NT + 1)) * r.exp()
        return self.p(s) + acb(arb(0, tail.upper()), arb(0, tail.upper()))

    def __call__(self, s0, dr):
        """encloses all values for |s - s0| <= dr, Re s >= -dr:  |exp(-sX) - exp(-s0 X)| <= dr exp(dr) there"""
        e = (self.W * dr * dr.exp()).upper()
        return self.mid(s0) + acb(arb(0, e), arb(0, e))


ONE = Entire([q(1, n + 1) for n in range(NT + 1)], arb(1))


class ExampleA:
    name = "A"
    def __init__(s):
        s.F = q(1, 6)
        s.R = arb(3)            # |chi(z) z/(z+F)...|: no zero with Re z >= 0, |z| >= 2F + 2 = 7/3, see BEWEIS.md
        assert s.R > 2 * s.F + 2

    def __call__(s, z0, r):
        # (z+F) chi(z) = 1 + F (1-exp(-6z))/z - (1-exp(-z))/z ; this multiple is used
        return 1 + s.F * 6 * ONE(6 * z0, 6 * r) - ONE(z0, r)


class ExampleB:
    name = "B"
    b, eta0, R0 = 8, 10, 2
    gam = {3: 10, 4: -15, 5: 6}

    def __init__(s):
        lo, hi = fmpq(1, 100), fmpq(1)
        assert s.f(arb(lo)) < 0 and s.f(arb(hi)) > 0
        while hi - lo > fmpq(1, 2 ** 200):
            m = (lo + hi) / 2; v = s.f(arb(m))
            if v > 0: hi = m
            elif v < 0: lo = m
            else: break
        s.F = arb(lo).union(arb(hi))
        s.setup(s.F)
        s.c = s.R0 / (1 - (-q(s.eta0)).exp() / 2)          # R0 = c (1 - E exp(-eta))
        s.R = arb(8)
        assert s.R > 3 + 4 * s.c / s.R0

    def weight(s, F):
        """moments of w(X) = exp(-F b int_0^X Gamma) on [0,1]; Taylor in the exponent, which lies in [0, F b/2]"""
        N = 45
        e = arb_poly([0, 0, 0, 0, q(5, 2), -3, 1]) * (-F * s.b)
        p, t = arb_poly([1]), arb_poly([1])
        for n in range(1, N + 1):
            t = t * e * q(1, n); p = p + t
        y = F * s.b / 2; rem = y ** (N + 1) * y.exp()
        for n in range(1, N + 2): rem = rem / n
        rem = arb(0, rem.upper())
        c = [p[i] for i in range(p.degree() + 1)]
        return lambda n: sum((ci / (i + n + 1) for i, ci in enumerate(c)), arb(0)) + rem

    def f(s, F):
        """increasing in F, zero at the equilibrium: F E(eta) + F int_0^oo exp(-F int_0^x Gamma) dx - R0"""
        return F * (s.eta0 + 1) + F * s.b * s.weight(F)(0) + (-F * s.b / 2).exp() - s.R0

    def setup(s, F):
        m = s.weight(F); mom = [m(n) for n in range(NT + 7)]
        s.G0 = Entire(mom, arb(1))
        s.gb = (-F * s.b / 2).exp()
        # int_0^1 Gamma(U) exp(-s(1-U)) dU:  int U^p (1-U)^n = p! n!/(p+n+1)!
        beta = lambda p, n: q(1, comb(p + n, p) * (p + n + 1))
        s.J = Entire([sum(g * beta(p, n) for p, g in s.gam.items()) for n in range(NT + 1)], q(1, 2))
        # int_0^1 w(A) int_0^A Gamma(U) exp(-s(A-U)) dU dA
        s.D = Entire([sum(g * beta(p, n) * mom[p + n + 1] for p, g in s.gam.items()) for n in range(NT + 1)], q(1, 2))

    def parts(s, z0, r):
        d = lambda x: acb(arb(0, x.upper()), arb(0, x.upper()))
        z = z0 + d(r); ex = lambda t: (-t * z0).exp() + d(t * r * (t * r).exp()) * (-t * z0.real).exp()
        b, F, e0 = arb(s.b), s.F, arb(s.eta0)
        fh = ex(e0) / (1 + z)
        G0 = b * s.G0(b * z0, b * r) + s.gb * ex(b) / (z + F)
        Gh = e0 * ONE(e0 * z0, e0 * r) + ex(e0) / (1 + z) + fh * G0
        M = b * b * s.D(b * z0, b * r) + s.gb * (b * s.J(b * z0, b * r) + 1 / F) / (z + F)
        u = 1 + z
        lam = s.c * (1 - (-e0).exp() * ex(e0) / (1 + u)) / u
        return Gh, lam, M

    def __call__(s, z0, r):
        Gh, lam, M = s.parts(z0, r)
        return Gh - s.F / s.R0 * lam * M


class ExampleD:
    """infectious for an Exp(1) time, then immune for exactly 10, R0 = 2; the multiple z + a + a (1-exp(-10z))/z of chi"""
    name = "D"
    def __init__(s):
        s.F = q(1, 11); s.R = arb(1)
        assert s.F + 2 * s.F / s.R < s.R                  # no zero with Re z >= 0, |z| >= 1

    def __call__(s, z0, r):
        return z0 + acb(arb(0, r.upper()), arb(0, r.upper())) + s.F + 10 * s.F * ONE(10 * z0, 10 * r)


def side(f, a, b, st):
    """change of arg f along the segment [a,b] (exact end points), st = [min |f|, pieces]"""
    m = (a + b) / 2; r = mag(b - a) / 2
    v = f(m, r)
    c = f(m, arb(0)); w = v / c if not c.contains(0) else None
    if w is None or not (w.real > 0) or not (v.abs_lower() > 0):
        assert mag(b - a) > 1e-9, "zero on the boundary?"
        return side(f, a, m, st) + side(f, m, b, st)
    st[0] = min(st[0], float(v.abs_lower())); st[1] += 1
    # w lies in the right half plane on the whole piece, so the principal argument is continuous along it
    return (f(b, arb(0)) / c).log().imag - (f(a, arb(0)) / c).log().imag


def task(job):
    ex, a, b = job                                       # end points as (x, y) pairs of (numerator, denominator)
    pt = lambda p: acb(arb(fmpq(*p[0])), arb(fmpq(*p[1])))
    st = [1e9, 0]
    v = side(EX[ex], pt(a), pt(b), st)
    return math.nextafter(float(v.lower()), -9e9), math.nextafter(float(v.upper()), 9e9), st


def count(ex, x0, x1, y0, y1, h=fmpq(1, 4)):
    """number of zeros in the rectangle"""
    P = [(x0, y0), (x1, y0), (x1, y1), (x0, y1), (x0, y0)]
    jobs = []
    fr = lambda t: (int(t.p), int(t.q))
    for (a, b), (c, d) in zip(P, P[1:]):
        L = max(abs(c - a), abs(d - b)); n = int((L / h).ceil()) if L > h else 1
        pt = lambda i: (fr(a + (c - a) * fmpq(i, n)), fr(b + (d - b) * fmpq(i, n)))
        jobs += [(ex.name, pt(i), pt(i + 1)) for i in range(n)]
    if len(jobs) > 40:
        with multiprocessing.get_context("fork").Pool() as pool: res = pool.map(task, jobs, chunksize=1)
    else: res = [task(j) for j in jobs]
    tot = sum((arb(l).union(arb(u)) for l, u, _ in res), arb(0))
    w = tot / (2 * arb.pi()); k = w.unique_fmpz()
    assert k is not None and w.rad() < 0.01
    return int(k), [min(r[2][0] for r in res), sum(r[2][1] for r in res)]


def report(ex, box):
    print("Example %s: F* = %s" % (ex.name, ex.F.str(25)))
    R = fmpq(int(float(ex.R)))
    n, st = count(ex, fmpq(0), R, -R, R)
    print("  zeros with Re z > 0 (inside [0,%s] x [-%s,%s], none on the boundary, none outside): %d   (%d pieces)" % (R, R, R, n, st[1]))
    x0, x1, y0, y1 = box
    k, st = count(ex, x0, x1, y0, y1, fmpq(1))
    print("  zeros in [%s, %s] x [%s, %s]: %d" % (x0, x1, y0, y1, k))
    assert n == 2 and k == 1 and x0 > 0


def lower_bound(f, a, b, m):
    """checks |f| > m on the whole segment"""
    c = (a + b) / 2; r = mag(b - a) / 2
    if f(c, r).abs_lower() > m: return
    assert mag(b - a) > 1e-6
    lower_bound(f, a, c, m); lower_bound(f, c, b, m)


if __name__ == "__main__":
    A = ExampleA()
    EX = {"A": A, "B": ExampleB(), "D": ExampleD()}
    D = 10 ** 6
    report(A, (fmpq(66790, D), fmpq(66850, D), fmpq(702950, D), fmpq(703050, D)))
    # Example C: infectivity proportional to 2 on [0,1) plus eps (1 - t/6) on [0,6), same R0. f changes by at most 3 eps.
    m = q(9, 100)
    for a, b in ((acb(0, -3), acb(0, 0)), (acb(0, 0), acb(0, 3)), (acb(0, 3), acb(3, 3)), (acb(3, 3), acb(3, -3)), (acb(3, -3), acb(0, -3))):
        lower_bound(A, a, b, m)
    print("Example C: |f_A| > 0.09 on the boundary, so exactly 2 zeros with Re z > 0 and none on the axis for 0 <= eps <= 0.03")
    report(EX["D"], (fmpq(18940, D), fmpq(18960, D), fmpq(386480, D), fmpq(386500, D)))
    report(EX["B"], (fmpq(27461, D), fmpq(27462, D), fmpq(300741, D), fmpq(300742, D)))

"""Independent check of example 5 in altersstruktur-staedte/BEWEIS.md (written from the text, not from the author's code).

Two identical cities, w = 0, b = 1, life span 75, no death before 75:
    x = co F(x; 0) + cx F(y; 40),   y = co F(y; 0) + cx F(x; 40),   F(J; c) = int_c^75 i(a; J) da .
All statements marked [proved] come from interval arithmetic with outward rounding.

Method, different from two_cities_certificate.py:
  * Equilibria (mpmath.iv): ALL solutions in (0, oo)^2 are located by bisection with an interval Newton test, so the count is exact.
  * Stability (sample values of D in Arb balls, constants in mpmath.iv): the response to J + e^{zt} is a Laplace transform  R(z) = int_0^75 e^{-zv} kappa(v) dv  with the real kernel
        kappa(v) = (e^{-J max(c,v)} - e^{-75 J})/J * (g e^{-(g-J)v} - J)/(g - J) .
    Zeros of D(z) = (1 - co Rx0)(1 - co Ry0) - cx^2 Rx40 Ry40 are counted by the winding of D along Re z = -eps.  Between the
    sample points |D| is controlled by a Lipschitz constant from int v |kappa|, not by evaluating D on balls.
"""
from multiprocessing import get_context
from mpmath import iv, mpf, mp
import mpmath
from flint import acb, arb, ctx

iv.prec = 70
ctx.prec = 70
mp.prec = 70
OM = iv.mpf(75)
I = iv.mpf


def hull(a, b):
    return iv.mpf([a, b])


def low(x):
    return mpf(x.a)


def up(x):
    return mpf(x.b)


def mid(x):
    return mpf(x.mid)


# ---------- equilibria ----------
def E0(q, c):                                  # int_c^75 e^{-qa} da
    return (iv.exp(-q * c) - iv.exp(-q * OM)) / q


def E1(q, c):                                  # int_c^75 a e^{-qa} da
    return ((c + 1 / q) * iv.exp(-q * c) - (OM + 1 / q) * iv.exp(-q * OM)) / q


class City:
    def __init__(self, g, co, cx, c=40):
        self.g, self.co, self.cx, self.c = I(g), co, cx, I(c)

    def F(self, J, c):
        return J * (E0(J, c) - E0(self.g, c)) / (self.g - J)

    def dF(self, J, c):                        # derivative in J
        g = self.g
        return g * (E0(J, c) - E0(g, c)) / (g - J)**2 - J * E1(J, c) / (g - J)

    def Fm(self, J, c):                        # mean value form
        m = I(mid(J))
        a, b = self.F(m, c) + self.dF(J, c) * (J - m), self.F(J, c)
        return hull(max(low(a), low(b)), min(up(a), up(b)))

    def H(self, x, y, f):
        return (x - self.co * f(x, I(0)) - self.cx * f(y, self.c), y - self.co * f(y, I(0)) - self.cx * f(x, self.c))

    def jac(self, x, y):
        return (1 - self.co * self.dF(x, I(0)), -self.cx * self.dF(y, self.c),
                -self.cx * self.dF(x, self.c), 1 - self.co * self.dF(y, I(0)))

    def newton(self, X, Y):
        """interval Newton (Krawczyk) operator on the box; returns the image and whether it lies inside."""
        mx, my = I(mid(X)), I(mid(Y))
        a, b, c, d = (mid(t) for t in self.jac(mx, my))
        det = a * d - b * c
        if abs(det) < mpf(10)**-8:
            return None
        P = [I(t) for t in (d / det, -b / det, -c / det, a / det)]
        h = self.H(mx, my, self.F)
        e, f, g, k = self.jac(X, Y)
        M = (1 - P[0] * e - P[1] * g, -P[0] * f - P[1] * k, -P[2] * e - P[3] * g, 1 - P[2] * f - P[3] * k)
        nx = mx - (P[0] * h[0] + P[1] * h[1]) + M[0] * (X - mx) + M[1] * (Y - my)
        ny = my - (P[2] * h[0] + P[3] * h[1]) + M[2] * (X - mx) + M[3] * (Y - my)
        return nx, ny

    def all_equilibria(self):
        """Every solution with x, y > 0.
        w = 0: everybody is infected at most once, so F <= 1/g and x, y <= top := (co + cx)/g.
        Small values: x >= co F(x;0), and F(x;0)/x > 1/co for 0 < x <= tiny (F/x falls in x, Theorem C), so x, y > tiny."""
        top = up((self.co + self.cx) / self.g) * mpf(1.0001)
        tiny = mpf(1) / 1000
        assert low(self.co * self.F(I(tiny), I(0)) / tiny) > 1
        todo, found, boxes = [(tiny, top, tiny, top)], [], 0
        while todo:
            x0, x1, y0, y1 = todo.pop()
            boxes += 1
            X, Y = hull(x0, x1), hull(y0, y1)
            h = self.H(X, Y, self.Fm)
            if any(low(t) > 0 or up(t) < 0 for t in h):
                continue
            if x1 - x0 < 0.02 and y1 - y0 < 0.02:
                n = self.newton(X, Y)
                if n is not None:
                    a0, a1, b0, b1 = max(low(n[0]), x0), min(up(n[0]), x1), max(low(n[1]), y0), min(up(n[1]), y1)
                    if a0 > a1 or b0 > b1:
                        continue                          # no zero in the box
                    if low(n[0]) > x0 and up(n[0]) < x1 and low(n[1]) > y0 and up(n[1]) < y1:
                        for _ in range(8):                # exactly one zero; shrink
                            n = self.newton(*n)
                        found.append(n)
                        continue
                    if (a1 - a0) * (b1 - b0) < 0.5 * (x1 - x0) * (y1 - y0):
                        # a zero of the box lies in the intersection; widen a little so that it can become interior
                        ex, ey = (a1 - a0) / 20 + mpf(10)**-15, (b1 - b0) / 20 + mpf(10)**-15
                        todo.append((a0 - ex, a1 + ex, b0 - ey, b1 + ey))
                        continue
            assert x1 - x0 > 1e-12, "cannot decide a box"
            if x1 - x0 > y1 - y0:
                m = x0 + (x1 - x0) * mpf(0.4871)
                todo += [(x0, m, y0, y1), (m, x1, y0, y1)]
            else:
                m = y0 + (y1 - y0) * mpf(0.4871)
                todo += [(x0, x1, y0, m), (x0, x1, m, y1)]
        out = []                                          # merge copies of the same zero (widened boxes can overlap)
        for n in found:
            if not any(up(n[0]) >= low(o[0]) and low(n[0]) <= up(o[0]) and up(n[1]) >= low(o[1]) and low(n[1]) <= up(o[1]) for o in out):
                out.append(n)
            else:
                assert up(n[0]) - low(n[0]) < 1e-15      # overlap only at the size of rounding
        return out, boxes

    # ---------- stability ----------
    def response(self, J, c):
        """z -> R(z) = int_0^75 e^{-zv} kappa(v) dv, with kappa written as sums of coefficient * e^{-rate v}; Arb balls."""
        J = arb(mpmath.nstr(mid(J), 25), 1e-18)
        g, c0, om = arb(int(mid(self.g))), arb(int(mid(c))), arb(75)
        end, A, B = (-J * om).exp(), g / (g - J), -J / (g - J)          # phi(v) = A e^{-(g-J)v} + B
        k0 = ((-J * c0).exp() - end) / J
        terms = [(c0, om, A / J, g), (c0, om, B / J, J), (c0, om, -end * A / J, g - J), (c0, om, -end * B / J, arb(0))]
        if c0 > 0:
            terms += [(arb(0), c0, k0 * A, g - J), (arb(0), c0, k0 * B, arb(0))]

        def R(z):
            s = acb(0)
            for a, b, co, r in terms:
                q = z + r
                s += co * ((-q * a).exp() - (-q * b).exp()) / q
            return s
        return R

    def bounds(self, J, c, eps, n=1500):
        """Upper bounds for int |kappa| e^{eps v}, int v |kappa| e^{eps v} and |kappa(0)| + total variation (all with e^{eps v})."""
        g = self.g
        end = iv.exp(-J * OM)
        tail = lambda v: (iv.exp(-J * v) - end) / J       # falls in v
        phi = lambda v: (g * iv.exp(-(g - J) * v) - J) / (g - J)   # falls in v from 1 to a negative value
        m0 = m1 = I(0)
        grid = [mpf(75) * (mpf(k) / n)**2 for k in range(n + 1)]
        w = iv.exp(eps * OM)
        for a, b in zip(grid, grid[1:]):
            ta = tail(I(max(a, mid(c))))
            ph = I(max(up(abs(phi(I(a)))), up(abs(phi(I(b))))))
            m0 += ta * ph * (I(b) - I(a)) * iv.exp(eps * I(b))
            m1 += ta * ph * (I(b) - I(a)) * I(b) * iv.exp(eps * I(b))
        # variation of kappa e^{eps v}: each factor monotone, |phi| <= max(1, J/(g-J)) = 1
        var = w * tail(c) * (1 + (1 + J / (g - J)) + 1 + 1)
        return I(up(m0)), I(up(m1)), I(up(var))

    def unstable_zeros(self, x, y, eps=mpf(1) / 1000):
        """number of zeros of D with Re z >= -eps"""
        eps_i = I(1) / 1000
        assert all(up(t) - low(t) < 1e-18 for t in (x, y))
        P = [(self.response(J, c), self.bounds(J, c, eps_i)) for J in (x, y) for c in (I(0), self.c)]
        (rx0, bx0), (rx4, bx4), (ry0, by0), (ry4, by4) = P
        co, cx = self.co, self.cx

        ao, ax = (arb(mpmath.nstr(mid(100 * t), 5)) / 100 for t in (co, cx))      # 23/100, 24/5, ... exactly
        assert ao.overlaps(arb(str(mid(co)), 1e-15)) and ax.overlaps(arb(str(mid(cx)), 1e-15))

        def D(t):
            z = acb(-arb(1) / 1000, arb(t))
            return (1 - ao * rx0(z)) * (1 - ao * ry0(z)) - ax * ax * rx4(z) * ry4(z)
        # |D(t) - D(t')| <= L |t - t'| on the line
        L = up(co * bx0[1] * (1 + co * by0[0]) + co * by0[1] * (1 + co * bx0[0]) + cx * cx * (bx4[1] * by4[0] + bx4[0] * by4[1]))
        # |R(z)| <= variation / |z| for Re z >= -eps, so |D - 1| < 1 beyond T
        T = mpf(1)
        far = lambda T: up((1 + co * bx0[2] / T) * (1 + co * by0[2] / T) - 1 + cx * cx * bx4[2] * by4[2] / T**2)
        while far(T) >= mpf(0.9):
            T *= mpf(1.05)
        # winding: arg changes by less than pi/2 on each step because the step disc avoids 0
        t, d, turn, steps, dmin, L, T = 0.0, D(0.0), arb(0), 0, 1e9, float(L) * (1 + 1e-12), float(T) * (1 + 1e-12)
        while t < T:
            size = float(abs(d).lower())
            assert size > 0
            dmin = min(dmin, size)
            t1 = t + 0.9 * size / L
            d1 = D(t1)
            q = d1 * d.conjugate()
            assert q.real > 0                             # true because |d1 - d| <= 0.9 |d|
            turn += (q.imag / q.real).atan()
            t, d, steps = t1, d1, steps + 1
        assert d.real > 0                                 # |D - 1| < 1 at the end, principal argument
        last = (d.imag / d.real).atan()
        # contour: down the line from +iT to -iT (change -2 turn), back along the far arc inside |D - 1| < 1 (change 2 last)
        n = (2 * last - 2 * turn) / (2 * arb.pi())
        k = round(float(n))
        assert abs(n - k) < 0.01
        return k, dict(L=round(L, 1), T=round(T, 1), steps=steps, min_abs_D=float(f"{dmin:.3g}"))


def show(t):
    return mpmath.nstr(mid(t), 17) + " +/- " + mpmath.nstr((up(t) - low(t)) / 2, 2)


JOBS = [("example 1 (g = 6)", City(6, I(23) / 100, I(24) / 5)),
        ("example 2 (g = 26)", City(26, I(4) / 5, I(11))),
        ("control: coupling not tied to age (cx from age 0); exactly one, stable equilibrium expected (Theorem C)",
         City(6, I(23) / 100, I(24) / 5, 0))]


def equilibria(k):
    eq, boxes = JOBS[k][1].all_equilibria()
    ends = [[(low(t), up(t)) for t in e] for e in sorted(eq, key=lambda e: -mid(e[0]))]    # plain numbers can be pickled
    return ends, boxes


def zeros(job):
    k, e = job
    return JOBS[k][1].unstable_zeros(*(hull(*t) for t in e))


if __name__ == "__main__":
    with get_context("fork").Pool(4) as pool:
        eqs = pool.map(equilibria, range(len(JOBS)), chunksize=1)
        # exchanging the cities exchanges x and y and leaves D unchanged, so the mirror image needs no second count
        todo = [(k, n) for k in range(len(JOBS)) for n, e in enumerate(eqs[k][0]) if e[0][1] > e[1][0]]
        res = dict(zip(todo, pool.map(zeros, [(k, eqs[k][0][n]) for k, n in todo], chunksize=1)))
    for k, (name, c) in enumerate(JOBS):
        print("---", name)
        print("R0 =", show(c.co * (OM - E0(c.g, I(0))) / c.g + c.cx * (OM - c.c - E0(c.g, c.c)) / c.g))
        print(f"[proved] number of equilibria with infection: {len(eqs[k][0])}   ({eqs[k][1]} boxes)")
        for n, (x, y) in enumerate(eqs[k][0]):
            x, y = hull(*x), hull(*y)
            print("  J_A =", show(x), "  J_B =", show(y))
            r = res.get((k, n))
            if r:
                print(f"     [proved] zeros of D with Re z >= -1/1000: {r[0]}   {r[1]}")
            else:
                print("     mirror image of the one above")

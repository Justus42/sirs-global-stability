"""Strictly fixed booster intervals and long protection: numerical test of theorem 3 in SATZ.md.
Shape of the protection curve, R0 and doses per mean protection time are held fixed, T / infectious period grows.
Predicted unstable zero: z = i w0 sqrt(w(q0)) - ln(q0)/M with w0^2 = F gamma, w(q) = kappa + Q(M) q / (1 - E(M) q),
where q0 in (0,1) solves w0 M sqrt(w(q0)) = 2 pi k. Negative q0 with odd multiples of pi works the same way.
Part 1: leading zero. Part 2: true zeros next to the predicted ones with 0.4 < |q0| < 0.9, the range the proof covers.
With the argument "random": how often random cases are unstable at two fixed, very long protection times."""
import sys
import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaincc


class Fixed:
    def __init__(self, R0, T, cx, D, leaky=False, infectious=7.0, n=6000):
        """D = doses per person and mean protection time T"""
        self.R0, self.g, self.b = R0, 1 / infectious, R0 / infectious
        self.T, self.cx, self.leaky, self.n = T, cx, leaky, n
        D = D / T
        f = lambda M: (lambda e: 1 / M - D if e is None else e["doses"] - D)(self.eq(M))
        grid = np.linspace(.3 / D, 1.0 / D, 60); v = [f(M) for M in grid]
        j = [i for i in range(59) if v[i] > 0 >= v[i + 1]]
        self.e = self.eq(brentq(f, grid[j[0]], grid[j[0] + 1], xtol=1e-9)) if j else None

    def curves(self, M, F):
        h = M / self.n; a = np.arange(self.n + 1) * h; k = self.cx ** -2
        P = gammaincc(k, a * k / self.T)
        if self.leaky:
            s = 1 - P
            E = np.exp(-F * np.append(0, np.cumsum((s[1:] + s[:-1]) / 2) * h))
            return h, a, s, E, s * E
        # Q' = -P' - F Q, exact decay, loss placed in the middle of the step
        Q = np.zeros(self.n + 1); d = (P[:-1] - P[1:]) * np.exp(-F * h / 2); e = np.exp(-F * h)
        for j in range(self.n): Q[j + 1] = Q[j] * e + d[j]
        return h, a, None, P + Q, Q

    def eq(self, M):
        def f(F):
            h, a, s, E, Q = self.curves(M, F)
            B = 1 / (self.R0 * np.trapezoid(Q, dx=h))
            return F / self.b + B * np.trapezoid(E, dx=h) - 1, B
        lo = 1e-7 * self.g
        if f(lo)[0] >= 0: return None
        F = brentq(lambda x: f(x)[0], lo, self.b, xtol=1e-16, rtol=1e-11, maxiter=60)
        B = f(F)[1]
        return dict(M=M, F=F, B=B, y=F / self.b, doses=B - self.g * F / self.b)

    def prepare(self):
        e = self.e; M, F = e["M"], e["F"]
        h, a, s, E, Q = self.curves(M, F); n = self.n
        u = s if self.leaky else Q
        def corr(w):                     # int_0^{M-v} u(x) w(x + v) dx, trapezoid
            N = 4 * n; U, W = u.copy(), w.copy()
            c = np.fft.irfft(np.conj(np.fft.rfft(U, N)) * np.fft.rfft(W, N), N)[:n + 1]
            return h * (c - .5 * (u[0] * w + u[::-1] * w[-1]))
        if self.leaky: K1, K2 = corr(E), corr(Q)
        else: K1 = K2 = corr(np.ones(n + 1)) * np.exp(-F * a)
        w = np.ones(n + 1) * h; w[[0, -1]] = h / 2
        self.tab = a, w * E, w * Q, w * K1, w * K2
        self.EM, self.QM, self.kappa, self.w0 = E[-1], Q[-1], K2[0] / K1[0], np.sqrt(F * self.g)

    def H(self, z):
        a, E, Q, K1, K2 = self.tab; x = np.exp(-z * a); F, bB = self.e["F"], self.b * self.e["B"]
        return (z + F * bB * (K2 @ x)) * (E @ x) + F * (Q @ x) * (1 - bB * (K1 @ x))

    def newton(self, z):
        for _ in range(60):
            d = 1e-6 * abs(z); s = self.H(z) * 2 * d / (self.H(z + d) - self.H(z - d))
            if abs(s) > .3 * abs(z): s *= .3 * abs(z) / abs(s)
            z -= s
            if abs(s) < 1e-12 * abs(z): return z
        return None

    def predicted(self):
        """asymptotic zeros with q0 of both signs, |q0| < 1, fastest first"""
        M = self.e["M"]; w = lambda q: self.kappa + self.QM * q / (1 - self.EM * q)
        out = []
        r = lambda q: self.w0 * M * np.sqrt(max(w(q), 0))
        for m in range(1, int(r(1 - 1e-12) / np.pi) + 1):
            lo, hi = (1e-12, 1 - 1e-12) if m % 2 == 0 else (-1 + 1e-12, -1e-12)
            if (r(lo) - m * np.pi) * (r(hi) - m * np.pi) < 0:
                q = brentq(lambda q: r(q) - m * np.pi, lo, hi); out.append(-np.log(abs(q)) / M + 1j * m * np.pi / M)
        return sorted(out, key=lambda z: -z.real)

    def leading(self):
        """zero with the largest real part found from starts along the axis"""
        M = self.e["M"]; best = None
        for om in np.linspace(.4 / M, 2.2 * self.w0 + 8 / M, 60):
            for s in (0, .7 / M):
                z = self.newton(s + 1j * om)
                if z is not None and z.imag > 1e-9 and (best is None or z.real > best.real): best = z
        return best


def job(a):
    leaky, R0, cx, D, f = a
    c = Fixed(R0, 7 * f, cx, D, leaky)
    if c.e is None: return a, None
    c.prepare(); return a, (c.e, c.w0, c.leading())


def job2(a):
    leaky, R0, cx, D, f = a
    c = Fixed(R0, 7 * f, cx, D, leaky); c.prepare(); M = c.e["M"]
    pr = [z for z in c.predicted() if .4 < np.exp(-z.real * M) < .9]
    tr = [c.newton(z) for z in pr]
    return a, c.w0 * M, [(z * M, t * M) for z, t in zip(pr, tr) if t is not None], len(pr)


if __name__ == "__main__":
    from multiprocessing import Pool
    if "random" in sys.argv:         # how long is long enough? random cases at two fixed, very long protection times
        r = np.random.default_rng(3)
        J = [(bool(i % 2), 1.2 + 10 * r.random(), r.uniform(.3, 1), 10 ** r.uniform(-1.3, .3), 0) for i in range(64)]
        with Pool(4) as p:
            for f in (300, 3000):
                res = [x for x in p.map(job, [j[:4] + (f,) for j in J], chunksize=1) if x[1] is not None]
                print(f"T = {f} infectious periods, R0 1.2..11.2, cx 0.3..1, 0.05..2 doses per T: {len(res)} endemic, no unstable zero found in {sum(x[1][2] is None or x[1][2].real <= 0 for x in res)}")
        sys.exit()
    J = [(l, R0, cx, D, f) for l in (False, True) for R0, cx, D in ((2, 1, .5), (1.5, 1, .3), (3, .5, .5), (5, 1, 1), (3, 1, 1)) for f in (26, 52, 104, 208, 416, 832, 1664, 3328)]
    print("1. leading zero\nloss R0 cx doses per T | T / infectious period | w0 M | leading zero * M (Re > 0: unstable) | infected %")
    with Pool(4) as p:
        for (l, R0, cx, D, f), r in p.imap(job, J, chunksize=1):
            e, w0, z = r; M = e["M"]
            print("gradual " if l else "all-none", R0, cx, D, f"| {f:5d} | {w0*M:6.2f} | {z.real*M:+.4f} {z.imag*M:+.3f}i | {100*e['y']:.4f}")
        print("2. predicted zeros with 0.4 < |q0| < 0.9: number, all true zeros in Re z > 0?, largest distance * M")
        J2 = [(l, R0, cx, D, f) for l in (False, True) for R0, cx, D in ((2, 1, .5), (3, .5, .5), (5, 1, 1)) for f in (3328, 13312, 53248, 212992)]
        for (l, R0, cx, D, f), wm, q, n in p.imap(job2, J2, chunksize=1):
            print("gradual " if l else "all-none", R0, cx, D, f"| {f:5d} | {wm:6.1f} | {n} predicted, {len(q)} found, all unstable: {all(t.real > 0 for _, t in q)}, distance {max(abs(a - b) for a, b in q):.3f}")

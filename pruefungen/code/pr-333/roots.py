"""Independent rigorous check of the instability in examples A, B, C, D (review of pull request 333).

Written without using the author's programs. Ball arithmetic (python-flint).  Method (different from the author's, who
subdivides a rectangle and uses power series):
    Delta(z) = (z+F*) chi(z) = 1 + F*.E int (1-gamma)G e^{-zt}dt - (lambda^(z)/R0) (1 + F*^2 q^(z)),     q >= 0,
is 1 plus Laplace transforms of measures of known sign.  Hence |Delta'| <= C1 and |Delta''| <= C2 on Re z >= 0 with explicit
moments C1, C2, and |Delta-1| < 1 on |z| >= 3, Re z >= 0.  The number of zeros with Re z > 0 is the winding number along the
imaginary axis from -3i to 3i and the half circle |z| = 3.  The axis is walked with steps h, C1*h < |Delta|, so that no zero and
no turn can be missed.  Each zero is then located by Rouche's theorem in a small disc with C2.
For B: q(v) = int Gamma(u)(1-Gamma(u+v))G0(u+v)du, supported in [0,8], q <= 8."""
from flint import arb, acb, ctx, fmpq
ctx.prec = 200
Q = lambda a, b=1: arb(fmpq(a, b))
I = acb(0, 1)
lo = lambda x: x.lower()


def laplace_step(z, L):                      # int_0^L e^{-zt} dt
    return acb(L) if z.real == 0 and z.imag == 0 else (1 - (-z * L).exp()) / z


class A:
    name, F, C1, C2 = "A", Q(1, 6), Q(1, 6) * 18 + Q(1, 2), Q(1, 6) * 72 + Q(1, 3)
    out = 2 * Q(1, 6) + 2                    # |Delta - 1| <= out/|z|
    z0 = (0.0668, 0.7030)
    def D(s, z): return 1 + s.F * laplace_step(z, 6) - laplace_step(z, 1)


class D:
    # zeta = eta + 10, eta ~ Exp(1): E zeta^2 = 122, E zeta^3 = 1366;  int t e^{-t} = 1, int t^2 e^{-t} = 2
    name, F, C1, C2 = "D", Q(1, 11), Q(61, 11) + 1, Q(1366, 33) + 2
    out = 2 * Q(1, 11) + 2
    z0 = (0.0189, 0.3865)
    def D(s, z):
        # E int_0^zeta e^{-zt}dt = int_0^10 e^{-zt} dt + e^{-10z}/(1+z)
        return 1 + s.F * (laplace_step(z, 10) + (-10 * z).exp() / (1 + z)) - 1 / (1 + z)


class B:
    name, z0 = "B", (0.0275, 0.3007)
    b = 8
    def __init__(s):
        s.F = s.solveF(); F = s.F
        s.c = 2 / (1 - (-arb(10)).exp() / 2)
        s.G8 = (-4 * F).exp()
        # moments: (1-gamma)G <= 1 on [0, eta+8], eta = 10 + Exp(1): E(18+e)^2 = 362, E(18+e)^3 = 6918
        q = [F * F * 8 * Q(8 ** (k + 1), k + 1) for k in range(3)]
        p = [arb(1), s.c / 2, s.c]           # lambda/R0 <= (c/2)e^{-t}, mass 1
        s.C1 = F * 181 + p[1] * (1 + q[0]) + q[1]
        s.C2 = F * 2306 + p[2] * (1 + q[0]) + 2 * p[1] * q[1] + q[2]
        s.out = 2 * F + s.c * (1 + q[0])
    @staticmethod
    def IG(x):                               # int_0^x Gamma, Gamma(x) = 10s^3-15s^4+6s^5, s = x/8
        t = x / 8; return 8 * t**4 * (Q(5, 2) - 3 * t + t * t)
    def eqF(s, F):                           # F int G - R0 = F(11 + int_0^8 G0) + G0(8) - 2
        J = acb.integral(lambda x, _: (-F * s.IG(x)).exp(), 0, 8).real
        return F * (11 + J) + (-4 * F).exp() - 2
    def solveF(s):
        a, b = Q(1, 100), Q(1, 5)
        assert s.eqF(a) < 0 and s.eqF(b) > 0
        for _ in range(150):
            m = ((a + b) / 2).mid(); v = s.eqF(m)
            if v < 0: a = m
            elif v > 0: b = m
            else: break
        return a.union(b)
    def J(s, z, a):                          # int_0^a Gamma(u) e^{-z(a-u)} du, integration by parts
        c = {3: Q(10, 512), 4: Q(-15, 4096), 5: Q(6, 32768)}
        r = acb(0); e0 = acb(0); f = {3: 6, 4: 24, 5: 120}
        for n, cn in c.items():
            t = acb(cn) / z; k = n; sg = 1
            pw = a**n
            # int_0^a u^n e^{-z(a-u)}du = sum_j (-1)^j n!/(n-j)! a^{n-j}/z^{j+1} - (-1)^n n! e^{-za}/z^{n+1}
            co = acb(cn)
            for j in range(n + 1):
                r += co * a**(n - j) / z**(j + 1)
                co = -co * (n - j)
            e0 += acb(cn) * (-1)**n * f[n] / z**(n + 1)
        return r - e0 * (-z * a).exp()
    def D(s, z):
        F = s.F; zero = z.real == 0 and z.imag == 0
        G0 = lambda x: (-F * s.IG(x)).exp()
        J = (lambda a: s.IG(a)) if zero else (lambda a: s.J(z, a))
        E8 = (-8 * z).exp()
        g = acb.integral(lambda x, _: G0(x) * (-z * x).exp(), 0, 8) + s.G8 * E8 / (z + F)
        M = acb.integral(lambda x, _: G0(x) * J(x), 0, 8) + s.G8 * (J(acb(8)) + 1 / F) / (z + F)
        f = (-10 * z).exp() / (1 + z)
        Gh = laplace_step(z, 10) + (-10 * z).exp() * (1 - 1 / (1 + z)) / z + f * g if not zero else 11 + g
        w = z + 1
        lam = s.c * ((1 - (-10 * w).exp()) / w + (-10 * w).exp() / (w + 1))
        return (z + F) * (Gh - F / 2 * lam * M)


def walk(ex, R=3, frac=Q(1, 8)):
    """winding along the axis from 0 to iR; returns (angle, steps, lower bound of |Delta| on the axis)"""
    w = arb(0); v = ex.D(acb(0)); assert v.real > 0
    ang = arb(0); n = 0; mn = None; v0 = v
    while True:
        m = lo(abs(v)); assert m > 0
        h = (m * frac / ex.C1).lower().mid()
        h = arb(float(h) * .999)
        assert ex.C1 * h < m
        loc = float(m - ex.C1 * h / 2); mn = loc if mn is None else min(mn, loc)
        w1 = w + h; end = bool(w1 >= R)
        if end: w1 = arb(R)
        v1 = ex.D(acb(0, w1))
        ang += (v1 / v).arg(); n += 1; w, v = w1, v1
        if end: return ang, n, mn, v


def root(ex, digits=11):
    z = acb(*ex.z0); h = arb(2)**-60
    for _ in range(12):
        v = ex.D(z); d = (ex.D(z + h) - v) / h
        z = acb((z - v / d).real.mid(), (z - v / d).imag.mid())
    v = ex.D(z); d = (ex.D(z + h) - v) / h
    dl = lo(abs(d)) - ex.C2 * h                        # |Delta'(z)| from the difference quotient
    r = arb(10)**-digits; e = v.abs_upper()
    assert z.real > r and e + ex.C2 * r * r / 2 < dl * r   # exactly one zero in |.-z| <= r (Rouche)
    return z, r, dl


def main():
    for ex in (A(), D(), B()):
        assert ex.out / 3 < 1
        ang, n, mn, vR = walk(ex)
        # half circle from -3i to 3i stays in |Delta-1|<1, so its angle is 2 arg Delta(3i)
        N = (2 * vR.arg() - 2 * ang) / (2 * arb.pi())
        k = N.unique_fmpz(); assert k is not None and k >= 0
        z, r, dl = root(ex)
        print("Example %s: F* = %s   C1 <= %.2f  C2 <= %.1f" % (ex.name, ex.F.str(20), float(ex.C1.upper()), float(ex.C2.upper())))
        print("  zeros with Re z > 0: %s   (%d steps on [0,3i], none on the axis, |Delta| >= %.4f there)" % (k, n, mn))
        print("  exactly one zero within 1e-11 of %s + %s i" % (z.real.str(15, radius=False), z.imag.str(15, radius=False)))
        if ex.name == "A":
            arc = 1 - ex.out / 3
            m = min(mn, float(arc.lower())); assert m > 0.09
            print("Example C: |Delta_C - Delta_A| <= 3 eps <= 0.09 < %.4f <= |Delta_A| on the contour: also 2 zeros for 0 <= eps <= 0.03" % m)
    # controls that must find no zero in Re z > 0: A with lambda and gamma of the SIS model (no protection): Delta = 1 + F/(..)
    class Short(A):                          # infectious 1, protected 1/2 afterwards, R0 = 2: F* = 2/3
        name, F, C1, C2 = "control", Q(2, 3), Q(2, 3) * Q(9, 8) + Q(1, 2), Q(2, 3) * Q(9, 8) + Q(1, 3)
        out = 2 * Q(2, 3) + 2
        def D(s, z): return 1 + s.F * laplace_step(z, Q(3, 2)) - laplace_step(z, 1)
    ex = Short(); ang, n, mn, vR = walk(ex, 4)
    print("Control (protection only 1/2 after recovery): zeros with Re z > 0:", ((2 * vR.arg() - 2 * ang) / (2 * arb.pi())).unique_fmpz())


if __name__ == "__main__":
    main()

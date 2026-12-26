"""Theorem E of PR 319, own check. (i) Z = K2^ m^ - K1^ f^ from the definitions by symbolic integration, compared with
formula (4). (ii) zero with Re z > 0 enclosed with mpmath interval arithmetic: |Phi| > 0 on a small circle and winding 1.
(iii) all zeros of Phi in a rectangle 0 < Re z < 8, |Im z| < 40 by the argument principle (floating point)."""
import mpmath as mp
import sympy as sp
import numpy as np


def symbolic():
    z, q, u, v = sp.symbols("z q u v", positive=True)
    p = 1 - q; T = sp.Rational(2, 3); one = sp.Integer(1)
    L = lambda pieces: sum(sp.integrate(sp.expand(g * sp.exp(-z * v)), (v, a, b)) for g, a, b in pieces)
    m = L([(one, 0, 1)]); f = L([(q, 0, T), (one, T, 1)])
    # K1(v) = int_0^{1-v} sigma;  K2(v) = int_0^{1-v} sigma(u) sigma(u+v) du, by hand on 0<v<1/3<2/3<1
    s = lambda a, b: q * (b - a)                                  # sigma = q part
    K1 = [(q * T + (1 - v - T), 0, one / 3), (q * (1 - v), one / 3, 1)]
    # u in (0, 1-v): sigma(u) = q for u < 2/3 else 1; sigma(u+v) = q for u < 2/3 - v else 1
    K2 = [(q * q * (T - v) + q * v + (1 - v - T), 0, one / 3),
          (q * q * (T - v) + q * (1 - v - (T - v)), one / 3, T),
          (q * (1 - v), T, 1)]
    Z = L(K2) * m - L(K1) * f
    w = sp.exp(-z / 3)
    Phi = q * z * (1 - w) * (1 + 2 * w) + p * (z - 3 + 3 * w) * (1 + w)
    return sp.simplify(sp.expand((Z - p * (1 - w) / (3 * z ** 3) * Phi).rewrite(sp.exp)))


def phi(z, q, m):
    w = m.exp(-z / 3)
    return q * z * (1 - w) * (1 + 2 * w) + (1 - q) * (z - 3 + 3 * w) * (1 + w)


def enclose(num, rad=mp.mpf("0.01"), n=400):
    q = mp.mpf(num) / 100
    z0 = mp.findroot(lambda z: phi(z, q, mp), mp.mpc(2.0 * num / 100, 9.3))
    iv = mp.iv; iv.dps = 30; qi = iv.mpf(num) / 100
    boxes = []
    for k in range(n):                                            # boxes that cover the circle
        t = [mp.mpf(2) * mp.pi * (k + d) / n for d in (0, 1)]
        X, Y = [rad * mp.cos(s) for s in t], [rad * mp.sin(s) for s in t]
        e = rad * (2 * mp.pi / n) ** 2                            # sagitta bound, generous
        b = iv.mpc(iv.mpf([z0.real + min(X) - e, z0.real + max(X) + e]), iv.mpf([z0.imag + min(Y) - e, z0.imag + max(Y) + e]))
        boxes.append(phi(b, qi, iv))
    ok = all(not (0 in b.real and 0 in b.imag) for b in boxes)
    turn = mp.mpf(0); c = [mp.mpc(b.real.mid, b.imag.mid) for b in boxes]
    for a, b in zip(c, c[1:] + c[:1]):
        turn += mp.arg(b / a)
    return z0, ok and max(abs(mp.arg(b / a)) for a, b in zip(c, c[1:])) < 1, int(mp.nint(turn / (2 * mp.pi))), z0.real - rad - rad / 100 > 0


def count(q, x0=1e-3, x1=8., y=40.):
    f = lambda z: phi(z, q, np)
    c = [x0 - 1j * y, x1 - 1j * y, x1 + 1j * y, x0 + 1j * y, x0 - 1j * y]
    pts = np.concatenate([np.linspace(a, b, 200000) for a, b in zip(c, c[1:])])
    v = f(pts)
    return round(np.angle(v[1:] / v[:-1]).sum() / 2 / np.pi)


if __name__ == "__main__":
    print(__doc__)
    print("(i) Z - formula (4) simplifies to", symbolic())
    print("    z = 3 ln 2 + 3 pi i, q = 1: |Phi| =", mp.nstr(abs(phi(3 * mp.log(2) + 3j * mp.pi, 1, mp)), 3))
    for num in (99, 90, 70, 50, 30, 20, 10, 5):
        z0, ok, wind, right = enclose(num)
        print(f"q={num/100:.2f} zero near {mp.nstr(z0, 9)}: Phi != 0 on circle radius 0.01 (intervals): {ok}, winding {wind}, disc in Re z > 0: {bool(right)}; zeros in 0<Re z<8, |Im z|<40: {count(num / 100)}")
    z0, ok, wind, right = enclose(1, rad=mp.mpf("0.002"))
    print(f"q=0.01 zero near {mp.nstr(z0, 9)}: {ok}, winding {wind}, {bool(right)}; e^Re z at q=0.3: {mp.nstr(mp.exp(1.0219370), 4)}")

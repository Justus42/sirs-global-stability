"""Counterexample to part (b) of the conjecture in PR 319, SATZ.md section 7 (gradual loss, dates not moved by infection,
R0 <= 10, short infection).  Purely random boosters with rate nu: then it does not matter whether infection moves the date.
  sigma = 1/5 on [0,1), 1/4 on [1,21/10), 1 afterwards;   F = 10;   nu = 1/10 (mean interval 10).
(1) Limit of short infection: Z = K2^ m^ - K1^ f^ (SATZ.md (2)) equals (int f W) m^ - (int m W) f^ with
    W' = sigma - z W, W(0) = 0, m = exp(-nu a - F int sigma), f = sigma m: elementary on every step of sigma.
    Zero with Re z > 0 enclosed with mpmath interval arithmetic (Z != 0 on a circle, winding 1).
    By SATZ.md theorem D, part 1, and Hurwitz (as in theorem E) smooth curves sigma near these steps, with the same F and nu,
    are unstable for every sufficiently short infection; R0 -> 1 / mean susceptibility.
(2) Independent check without any of these formulas: ODE with N clock stages per time unit and an infected compartment,
    eigenvalue nearest to the predicted zero, infectious period 1/gamma.
(3) The same sigma with exactly fixed dates (interval L), exact Markov chain with step 1/m, kernel (5) of SATZ.md."""
import mpmath as mp
import numpy as np
from any_interval import g_gradual


def Zfun(z, C, num):
    """C: context (mp or mp.iv), num: converts a rational given as (p, q)"""
    a = [num(0, 1), num(1, 1), num(21, 10)]; s = [num(1, 5), num(1, 4), num(1, 1)]; F, nu = num(10, 1), num(1, 10)
    fW = mW = mh = fh = Im = If = num(0, 1); W = num(0, 1); M = num(1, 1)
    for i in range(3):
        r = nu + F * s[i]; e = C.exp(-z * a[i])
        if i < 2:
            l = a[i + 1] - a[i]; E, Ez = C.exp(-r * l), C.exp(-(r + z) * l)
        else:
            E = Ez = num(0, 1)
        I1, I2 = M * (1 - E) / r, M * (1 - Ez) / (r + z)      # int m, int m e^{-z(s-a_i)} on this step
        w = s[i] / z * I1 + (W - s[i] / z) * I2               # int m W
        mW += w; fW += s[i] * w; mh += e * I2; fh += s[i] * e * I2; Im += I1; If += s[i] * I1
        if i < 2:
            W = s[i] / z + (W - s[i] / z) * C.exp(-z * l); M = M * E
    return fW * mh - mW * fh, Im / If


def enclose(rad, n=600):
    z0 = mp.findroot(lambda z: Zfun(z, mp, lambda p, q: mp.mpf(p) / q)[0] * 1e4, mp.mpc(.016, 6.126))
    iv = mp.iv; iv.dps = 40; num = lambda p, q: iv.mpf(p) / q; v = []
    for k in range(n):
        t = [2 * mp.pi * (k + d) / n for d in (0, 1)]; X = [rad * mp.cos(s) for s in t]; Y = [rad * mp.sin(s) for s in t]
        e = rad * (2 * mp.pi / n) ** 2
        v.append(Zfun(iv.mpc(iv.mpf([z0.real + min(X) - e, z0.real + max(X) + e]), iv.mpf([z0.imag + min(Y) - e, z0.imag + max(Y) + e])), iv, num)[0])
    ok = all(not (0 in b.real and 0 in b.imag) for b in v)
    c = [mp.mpc(b.real.mid, b.imag.mid) for b in v]; d = [mp.arg(b / a) for a, b in zip(c, c[1:] + c[:1])]
    R0 = Zfun(iv.mpc(1), iv, num)[1]
    return z0, ok and max(abs(x) for x in d) < 1, int(mp.nint(sum(d) / (2 * mp.pi))), z0.real - rad * mp.mpf("1.01") > 0, R0


def stages(N, g, z):
    """x_i' = N x_{i-1} - (N + nu + F s_i) x_i,  x_0' = nu sum x + g y - ..,  y' = beta y sum s x - g y, linearised; for given z the
    stages are solved one after the other for unit inflow and for unit disturbance of y, Newton for the remaining equation"""
    n = int(2.1 * N) + 1; a = (np.arange(n) + .5) / N          # last stage: clock beyond 2.1
    s = np.where(a < 1, .2, .25); s[-1] = 1.; F, nu = 10., .1
    out = (nu + F * s + np.where(np.arange(n) < n - 1, N, 0)).tolist()
    x = [1. / out[0]]
    for i in range(1, n):
        x.append(N * x[-1] / out[i])
    x = np.array(x); y = F * (s @ x) / g; t = x.sum() + y; x /= t; y /= t; b = F / y
    src = (b * s * x).tolist(); sl = s.tolist()

    def f(z):
        p = 1 / (z + out[0]); r = -src[0] / (z + out[0]); P, R, SP, SR = p, r, sl[0] * p, sl[0] * r
        for i in range(1, n):
            q = z + out[i]; p = N * p / q; r = (N * r - src[i]) / q; P += p; R += r; SP += sl[i] * p; SR += sl[i] * r
        B = (nu * R + g) / (1 - nu * P)                          # inflow to stage 0 per unit disturbance of y
        return z - F * (B * SP + SR)                             # beta sum s x = g at the equilibrium
    for _ in range(25):
        d = f(z) / ((f(z + 1e-5) - f(z - 1e-5)) / 2e-5); z -= d * min(1, .2 / abs(d))
        if abs(d) < 1e-9:
            break
    return z, b / g


def newton(f, z):
    for _ in range(80):
        d = f(z) / ((f(z + 1e-5) - f(z - 1e-5)) / 2e-5); z -= d * min(1, .2 / abs(d))
        if abs(d) < 1e-10:
            return z if z.imag > .5 else complex(-9)
    return complex(-9)


def fixed(L, m, w=6.12, gamma=None):
    n = int(round(L * m)); a = (np.arange(2 * n) + .5) / m; s = np.where(a < 1, .2, np.where(a < 2.1, .25, 1.))
    g, S = g_gradual(s, 10., 1 / m, n); k = np.array([g[:n - c, c].sum() for c in range(n)]); lag = np.arange(n) / m; k[0] /= 2
    S = S.mean(); G = 10. * gamma / S / (L * m * m) if gamma else 1.       # variant K: z + F beta khat = 0, beta = gamma / S
    f = lambda z: (z if gamma else 0) + G * (k * np.exp(-z * lag)).sum()
    z = 1j * w if not gamma else max((newton(f, 1j * x) for x in np.linspace(3, 7, 9)), key=lambda q: q.real)
    if gamma:
        return z, 1 / S
    for _ in range(60):
        d = f(z) / ((f(z + 1e-5) - f(z - 1e-5)) / 2e-5); z -= d * min(1, .2 / abs(d))
    return z, 1 / S


if __name__ == "__main__":
    print(__doc__)
    z0, ok, wind, right, R0 = enclose(mp.mpf("0.005"))
    print("(1) zero near", mp.nstr(z0, 10), "| Z != 0 on circle of radius 0.005 (intervals):", ok, "| winding", wind, "| disc in Re z > 0:", bool(right), "| R0 in", R0)
    zt = complex(z0)
    print("(2) stage model: gamma, eigenvalue, R0")
    for N, g in ((500, 1e8), (2000, 1e8), (8000, 1e8), (8000, 1e7), (8000, 1e6), (8000, 1e5), (8000, 1e4), (8000, 3e3), (8000, 1e3), (8000, 300.)):
        z, r = stages(N, g, zt)
        print(f"    N={N} gamma={g:.0e}: {z.real:+.5f}{z.imag:+.4f}i  R0={r:.3f}")
    print("(3) exactly fixed interval L")
    for L in (4, 6, 8, 12):
        r = [fixed(L, m) for m in (100, 200, 300)]
        print(f"    L={L}: " + "  ".join(f"m={m}: {z.real:+.4f}{z.imag:+.3f}i" for m, (z, _) in zip((100, 200, 300), r)) + f"  R0={r[-1][1]:.2f}")
    print("    finite infectious period in variant K, m=200, leading zero found from starts 3i..7i:")
    for L in (8, 12):
        print(f"    L={L}: " + "  ".join(f"gamma={g:g}: {z.real:+.3f}{z.imag:+.2f}i" for g, z in ((g, fixed(L, 200, gamma=g)[0]) for g in (100., 300., 1000., 1e4))))

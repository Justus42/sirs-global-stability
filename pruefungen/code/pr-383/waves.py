"""Reviewer check of Satz 2 and Folgerungen 3-5 (PR 383): explicit waves, own construction and own solver."""
import numpy as np
from scipy.optimize import brentq, fsolve, minimize_scalar

def gam(k, th=None):
    th = 1 / k if th is None else th
    return lambda s: (1 + th * s)**(-k + 0j)
def atoms(ts, ps):
    return lambda s: sum(p * np.exp(-s * x) for x, p in zip(ts, ps))
def unif(a, b):
    return lambda s: (np.exp(-s * a) - np.exp(-s * b)) / (s * (b - a))

# name: (Laplace transform of zeta, T, survival function)
LAWS = {
    "gamma 2.2": (gam(2.2), 1.0), "gamma 3": (gam(3), 1.0), "gamma 4": (gam(4), 1.0),
    "fixed": (atoms([1.], [1.]), 1.0), "lattice {1,2}": (atoms([1., 2.], [.5, .5]), 1.5),
    "atom at 0 (30%), rest fixed": (atoms([0., 1.], [.3, .7]), .7),
    "uniform [0.5,1]": (unif(.5, 1.), .75),
    "Exp(5)+gamma 1.5": (lambda s: 5 / (5 + s) * gam(1.5)(s), 1.2),
    "Exp(1)+gamma 1.2": (lambda s: 1 / (1 + s) * gam(1.2)(s), 2.0),
}
Phat = lambda f, w: (1 - f(1j * w)) / (1j * w)
def bound(f, T, w):
    p = Phat(f, w)
    return 1 + 2 * T * (-p.real) / abs(p)**2 if p.real < 0 else 1.
OMEGA = {"fixed": 4.2, "lattice {1,2}": 2.5, "atom at 0 (30%), rest fixed": 4.2}  # bound is infinite where P^ -> 0
def best(f, T):
    ws = np.linspace(.05, 200, 400001)
    p = Phat(f, ws)
    b = np.where(p.real < 0, 1 + 2 * T * (-p.real) / abs(p)**2, 1.)
    i = b.argmax()
    return ws[i], b[i]

def bump(h):  # transform of (1-cos(2 pi t/h))/h on [0,h]
    def g(s):
        s = np.asarray(s, complex)
        a = 2j * np.pi / h
        e = lambda z: np.where(abs(z) < 1e-9, h, (1 - np.exp(-z * h)) / np.where(abs(z) < 1e-9, 1, z))
        return (e(s) - (e(s - a) + e(s + a)) / 2) / h
    return g

def wave(name, frac, amp=0.05, N=48):
    f, T = LAWS[name]
    w, b = best(f, T)
    if name in OMEGA:
        w = OMEGA[name]; b = bound(f, T, w)
    R0 = 1 + frac * (b - 1); Fs = (R0 - 1) / T
    p1 = Phat(f, w); A, B = -p1.real, -p1.imag
    th = 2 * np.arctan2(A, B); eps0 = Fs * abs(p1)**2 / (2 * A); d0 = th / w
    h = .05 * min(d0, np.pi / w - d0); g = bump(h)
    n = np.arange(0, N + 1)
    ph = np.r_[T, Phat(f, w * n[1:])]
    lh = lambda e, d: g(1j * w * n) * ((1 - e) + e * np.exp(-1j * w * n * d))
    lam1 = lambda v: (lambda z: [z.real, z.imag])((1 + Fs * ph - lh(*v))[1])
    e1, d1 = fsolve(lam1, [eps0, d0], xtol=1e-12)
    Lam = 1 + Fs * ph - lh(e1, d1)
    others = abs(np.delete(Lam, 1)).min()
    M = 4 * N; x = 2 * np.pi * np.arange(M) / M
    conv = lambda c, k: np.fft.irfft(np.r_[c * k, np.zeros(M // 2 - N)], M)
    def coeff(v):
        c = np.zeros(N + 1, complex); c[0] = v[0]; c[1] = amp / 2 * M
        c[2:] = v[1:N] + 1j * v[N:2 * N - 1]
        return c
    def eq(v):
        c = coeff(v); e, d = v[-2:]
        u = conv(c, np.ones(N + 1)); lu = conv(c, lh(e, d)); pu = conv(c, ph)
        r = np.fft.rfft(1 + u - (1 - Fs * pu) * (1 + lu))[:N + 1]
        return np.r_[r[0].real, r[1].real, r[1].imag, r[2:].real, r[2:].imag]
    sol, info, ok, _ = fsolve(eq, np.r_[np.zeros(2 * N - 1), e1, d1], xtol=1e-13, full_output=True)
    c = coeff(sol); e, d = sol[-2:]
    u = conv(c, np.ones(N + 1)); S = (1 - Fs * conv(c, ph)) / R0; F = Fs * (1 + conv(c, lh(e, d)))
    res = abs(1 + u - (1 - Fs * conv(c, ph)) * (1 + conv(c, lh(e, d)))).max()
    supp_ok = 0 < e < 1 and d + h <= np.pi / w
    print(f"  {name:28s} w={w:8.4f} bound {b:.4f} R0={R0:.4f} eps0-d0 vs bumps {abs(e1-eps0):.0e} {abs(d1-d0):.0e} "
          f"min other |Lam| {others:.1e} residual {res:.0e} J/J* {1+u.min():.3f}..{1+u.max():.3f} S {S.min():.3f}..{S.max():.3f} "
          f"eps={e:.4f} d*w/pi={d*w/np.pi:.4f} shift of (eps,d) {abs(e-e1):.0e} {abs(d-d1):.0e} admissible {supp_ok}")
    return dict(w=w, R0=R0, Fs=Fs, e=e, d=d, h=h, c=c, conv=conv, M=M)

if __name__ == "__main__":
    print("Largest R0 bound over omega:")
    for k in (2.05, 2.2, 2.5, 3, 4, 6, 10):
        w, b = best(gam(k), 1.); print(f"  gamma {k:<5} cv {k**-.5:.3f}  R0 < {b:.4f}  period/T {2*np.pi/w:.3f}")
    for k in (1., 1.5, 2.):
        print(f"  gamma {k}: bound {best(gam(k), 1.)[1]:.4f} (1 = condition (b) not violated)")
    print("Waves, 5% first harmonic:")
    for name in LAWS:
        for fr in (.1, .5, .97):
            try: wave(name, fr)
            except Exception as ex: print("  FAILED", name, fr, ex)
    print("Dependence of lambda on the amplitude (gamma 3, half of the bound): the curve moves with a")
    for a in (.01, .05, .1, .2):
        wave("gamma 3", .5, amp=a)

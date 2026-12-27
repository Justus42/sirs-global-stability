"""Steps 2 to 6 of BEWEIS.md, carried out in numbers for three distributions, then checked in the time domain against the two
integral equations of IsCourse with quadrature that does not use Fourier series."""
import numpy as np
from scipy.special import gammaincc
def discrete(xs, ps):
    xs, ps = np.array(xs, float), np.array(ps)
    return (lambda w: (ps*np.exp(-1j*w*xs)).sum()), (lambda a: (ps[:, None]*(xs[:, None] > np.atleast_1d(a))).sum(0)), (ps*xs).sum(), np.sqrt((ps*xs**2).sum()/(ps*xs).sum()**2 - 1), xs.max()
def gamma(k):
    return (lambda w: (1 + 1j*w)**(-k)), (lambda a: gammaincc(k, np.atleast_1d(a))), k, 1/np.sqrt(k), 60.
cases = {"gamma, shape 3": (gamma(3), 2.2), "gamma, shape 2.2": (gamma(2.2), 8.), "atoms at 0, 2, 3.1": (discrete([0, 2, 3.1], [.1, .6, .3]), 1.9), "always 2": (discrete([2], [1.]), 2.4)}
M = 24; ns = np.arange(-M, M + 1)
for name, ((phi, Q, T, var, top), w) in cases.items():
    s = -phi(w).imag; c = phi(w).real; bound = 1 + 2*w*T*(-s)/(s*s + (1 - c)**2)
    assert s < 0
    R = 1 + .6*(bound - 1); Fs = (R - 1)/T
    P = np.array([T if n == 0 else (1 - phi(n*w))/(1j*n*w) for n in ns])
    z = 1 + Fs*P[M + 1]; assert abs(z) < 1 and z.imag < 0
    D = np.pi/w*1.02; assert Q(D)[0] > 0
    h = min(D - np.pi/w, .02/w)
    box = lambda t, h: np.array([1 if n == 0 else np.exp(-1j*n*w*t)*(1 - np.exp(-1j*n*w*h))/(1j*n*w*h) for n in ns])
    while not (abs(z/box(0, h)[M + 1]) < 1 and (z/box(0, h)[M + 1]).imag < .5*z.imag): h /= 2
    q = z/box(0, h)[M + 1]; e0 = abs(q - 1)**2/(2*(1 - q).real); th = -np.angle((q - (1 - e0))/e0); d = th/w
    assert 0 < e0 < 1 and 0 < d < np.pi/w and abs((1 - e0) + e0*np.exp(-1j*th) - q) < 1e-12
    k = h/4*(np.sqrt(5) - 1)/2*1.6; k = min(k, h/4); X = np.exp(-1j*w*k)
    step = lambda co: sum(co[j]*k*box(j*k, k) for j in range(len(co)))          # heights co on steps of width k
    g = np.poly([1, X, X.conj()])[::-1].real; gh = step(g)
    rp = np.poly([1, X.conj()])[::-1]; rp = rp/step(rp)[M + 1]; rph = step(rp); rmh = step(rp.conj())
    tau = .1*(1 - e0)/h/abs(g).max(); l0 = (1 - e0)*box(0, h) + e0*box(d, h) + tau*gh
    L = 1 + Fs*P - l0; others = np.abs(ns) != 1
    assert abs(L[~others]).max() < 1e-9
    a = 1.
    while True:                                                                    # largest amplitude (halving) with lam >= 0
        def E(x):
            v = np.where(others, x, .5); lh = l0 + x[M + 1]*rph + x[M - 1]*rmh
            conv = np.convolve(P*v, lh*v)[M:3*M + 1]
            return (1 + Fs*P - lh)*v + a*Fs*conv
        x = np.zeros(2*M + 1, complex); ok = False
        for _ in range(60):
            x = x - E(x)/np.where(others, L, -.5)
            if not np.isfinite(x).all() or abs(x).max() > 1e3: break
        if np.isfinite(x).all() and abs(E(x)).max() < 1e-13:
            add = tau*np.append(g, 0)[:4] + np.append((x[M + 1]*rp + x[M - 1]*rp.conj()).real, [0, 0])[:4]
            ok = ((1 - e0)/h + add).min() > 0
        if ok: break
        a /= 2
    v = np.where(others, x, .5); per = 2*np.pi/w
    J = lambda t: Fs/R*(1 + a*(v[None, :]*np.exp(1j*w*np.outer(np.ravel(t), ns))).sum(1).real)
    ell = lambda A: (1 - e0)/h*(A < h) + e0/h*((A >= d) & (A < d + h)) + sum(add[j]*((A >= j*k) & (A < (j + 1)*k)) for j in range(4))
    # time domain: S = 1 - int Q(a) J(t - a) da, F = R int ell(a) J(t - a) da, then J = S F
    def cells(br, m):                                                              # Gauss points on every smooth piece
        gx, gw = np.polynomial.legendre.leggauss(8); xs = []; ws = []
        for lo, hi in zip(br[:-1], br[1:]):
            c_ = np.linspace(lo, hi, m + 1)
            for u0, u1 in zip(c_[:-1], c_[1:]): xs.append((u0 + u1)/2 + (u1 - u0)/2*gx); ws.append((u1 - u0)/2*gw)
        return np.concatenate(xs), np.concatenate(ws)
    brQ = [0, 2, 3.1] if "atoms" in name else [0, top]
    aq, wq = cells(brQ, 60); al, wl = cells(sorted({0, k, 2*k, 3*k, 4*k, h, d, d + h}), 4)
    ts = np.linspace(0, per, 23); S = np.array([1 - (wq*Q(aq)*J(t - aq)).sum() for t in ts]); F = np.array([R*(wl*ell(al)*J(t - al)).sum() for t in ts])
    err = abs(J(ts) - S*F).max(); wrong = abs(J(ts*1.07 + .1) - S*F).max()
    print(f"{name}: variation {var:.3f}, w {w}, E sin {s:.4f}, bound {bound:.4f}, R {R:.4f}, amplitude {a:.4g}\n   S {S.min():.5f}..{S.max():.5f} (1/R {1/R:.5f}), F {F.min():.5f}..{F.max():.5f} (F* {Fs:.5f}), int ell {(wl*ell(al)).sum():.12f}, min ell on support {min(((1-e0)/h+add).min(), e0/h):.3g}, last infectious time {d+h:.3f} < {D:.3f}, Q there {Q(D)[0]:.3f}\n   largest |J - S F| = {err:.1e} (control, shifted J: {wrong:.1e}), least |Lambda_n| {abs(L[others]).min():.3f}")

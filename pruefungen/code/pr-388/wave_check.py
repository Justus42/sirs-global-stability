"""Own sample of a wave as in Satz 2 (floating point).  Law of pull request 388: c=1/4, risk 1/2 on [0,1], then 1/20.
The author puts mass at lag 0 and at a tiny lag d.  Here lambda is ONE smooth bump (cubic B-spline) near lag 2 pi/w,
unknowns: lag, width and the higher harmonics.  Afterwards the wave is tested in the time domain only:
P comes from numerical integration of its definition, convolutions are Gauss quadrature over the whole past."""
import numpy as np
from scipy.optimize import root

c, H, eta = .25, .5, .05
T = 1 / c + (1 - np.exp(-H)) / H + np.exp(-H) / eta
f = lambda s: c / (c + s) * (H * (1 - np.exp(-H - s)) / (H + s) + np.exp(-H - s) * eta / (eta + s))
Phat = lambda s: (1 - f(s)) / s
w, amp, N = 4.8, .3, 40
per = 2 * np.pi / w
p1 = Phat(1j * w); A, B = -p1.real, -p1.imag
R0 = 1 + T * A / abs(p1)**2                     # half of the allowed range
Fs = (R0 - 1) / T
n = np.arange(N + 1); M = 8 * N
ph = np.r_[T, Phat(1j * w * n[1:])]
lh = lambda m, h: np.exp(-1j * w * n * m) * np.sinc(w * n * h / 2 / np.pi)**4     # mean lag m, knot distance h
def syn(k): return np.fft.irfft(np.r_[k, np.zeros(M // 2 - N)], M) * M
def unpack(v):
    k = np.zeros(N + 1, complex); k[0] = v[0]; k[1] = amp / 2
    k[2:] = v[1:N] + 1j * v[N:2 * N - 1]
    return k, per + v[-2] * 1e-3, v[-1] * 1e-3
def eq(v):
    k, m, h = unpack(v); l = lh(m, h)
    r = np.fft.rfft(1 + syn(k) - (1 - Fs * syn(k * ph)) * (1 + syn(k * l)))[:N + 1] / M
    return np.r_[r[0].real, r[1:].real, r[1:].imag] * 1e3
d0 = Fs * B / w; var = max(2 * Fs * A / w**2 - d0**2, 1e-9)
v0 = np.r_[np.zeros(2 * N - 1), d0 * 1e3, np.sqrt(3 * var) * 1e3]
sol = root(eq, v0, tol=1e-13)
k, m, h = unpack(sol.x)
print(f"R0={R0:.4f} period={per:.5f} lag of infection {m:.6f}, sd {h/3**.5:.2e} = {h/3**.5/per:.2e} periods, "
      f"Fourier residual {abs(eq(sol.x)).max()/1e3:.1e}")

# time domain
Ss, Js = 1 / R0, Fs / R0
def J(t): return Js * (1 + 2 * np.real(np.exp(1j * w * np.multiply.outer(t, n)) @ np.r_[k[0] / 2, k[1:]]))
x, g = np.polynomial.legendre.leggauss(40)
def quad(a, b): return (b - a) / 2 * x + (a + b) / 2, (b - a) / 2 * g
def PD(s): return np.where(s < 1, np.exp(-H * s), np.exp(-H - eta * (s - 1)))
def P(t):                                       # P(I > t) + int_0^t c exp(-c(t-s)) P(D > s) ds
    out = np.exp(-c * t)
    cuts = [0.] + [z for z in np.r_[1., np.arange(6., 1200, 5.)] if z < t] + [t]
    for a, b in zip(cuts[:-1], cuts[1:]):
        if t - b > 200: continue
        s, q = quad(a, b); out += (q * c * np.exp(-c * (t - s)) * PD(s)).sum()
    return out
cuts = np.r_[0, .5, 1, 1 + .5 * np.arange(1, 1800)]
U, W = map(np.concatenate, zip(*[quad(a, b) for a, b in zip(cuts[:-1], cuts[1:])]))
PU = np.array([P(u) for u in U])
print(f"mean of P by quadrature {(W*PU).sum():.10f}, closed form {T:.10f}")
def spline(u):                                  # density of a sum of four uniforms, knot distance h
    z = abs(u) / h
    return np.where(z < 1, 2 / 3 - z**2 + z**3 / 2, np.where(z < 2, (2 - z)**3 / 6, 0)) / h
V, WV = map(np.concatenate, zip(*[quad(m + j * h, m + (j + 1) * h) for j in range(-2, 2)]))
ts = np.linspace(0, per, 41)
S = np.array([1 - (W * PU * J(t - U)).sum() for t in ts])
F = np.array([R0 * (WV * spline(V - m) * J(t - V)).sum() for t in ts])
Jt = J(ts)
print(f"time domain: max |J - S F| / J* = {abs(Jt - S*F).max()/Js:.1e},  J/J* in [{Jt.min()/Js:.3f}, {Jt.max()/Js:.3f}],"
      f"  S in [{S.min():.5f}, {S.max():.5f}], F > 0: {F.min() > 0}")
i = slice(0, 40)
print(f"(*) over one period: <J/S>exp<ln S>/<J> - 1 = {(Jt/S)[i].mean()*np.exp(np.log(S)[i].mean())/Jt[i].mean()-1:.3e}")
# how sharp must the lag be?  For small waves 1 - l^(iw) = -F* P^(iw), so E(1-cos w u)/E sin w u = A/B
ws = np.linspace(.5, 300, 3000001); q = Phat(1j * ws)
print(f"largest A/B over all w for this law: {(-q.real/-q.imag).max():.2e}")

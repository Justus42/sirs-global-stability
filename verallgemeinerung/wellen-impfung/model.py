"""Linear stability of the endemic state of an SIRS model with an arbitrary
protection curve P(t), with vaccination.  Time unit: mean infectious period.

Incidence i(t) = S(t) R0 int g(a) i(t-a) da,   g = density of infectiousness.
A(a) = share still infected or immune a time units after infection.
Vaccination, type A: susceptibles only, rate p, protection curve P_v.
             type B: everybody not infected, rate p, irrespective of status; the
                     protection clock restarts, vaccine and infection share P.
Characteristic function (type A), with hats for Laplace transforms:
    H(z) = (1 - g^(z)) (1 + p Pv^(z)) + F A^(z),    F = R0 i*,
analytic and bounded in Re z >= 0, H -> 1 at infinity, H(0) = F A^(0) > 0.
Number of unstable roots = -(change of arg H(iw), w from 0 to infinity)/pi.
"""
import numpy as np


def surv(z, mean, k):
    """Laplace transform of the survival curve of a Gamma(k) duration (real k>0);
    k = inf means a fixed duration."""
    z = np.asarray(z, complex)
    if np.isinf(k):
        d = -np.expm1(-z * mean)
    else:
        d = -np.expm1(-k * np.log1p(z * mean / k))
    out = np.full(z.shape, complex(mean))
    nz = z != 0
    out[nz] = d[nz] / z[nz]
    return out


def dens(z, mean, k):
    return 1 - z * surv(z, mean, k)


class Course:
    """Course of infection: latent period (mean L, shape kl), then infectious
    period (mean 1, shape ki).  Default: SIRS, exponential infectious period."""

    def __init__(self, L=0.0, kl=1, ki=1):
        self.L, self.kl, self.ki = L, kl, ki

    def g(self, z):
        lat = dens(z, self.L, self.kl) if self.L else 1.0
        return lat * surv(z, 1.0, self.ki)

    def A(self, z, Phat):
        z = np.asarray(z, complex)
        lat = dens(z, self.L, self.kl) if self.L else np.ones_like(z)
        first = surv(z, self.L, self.kl) if self.L else 0
        return first + lat * (surv(z, 1.0, self.ki) + dens(z, 1.0, self.ki) * Phat)


SIR = Course()


def parts(z, G, k, p=0.0, Gv=None, kv=None, course=SIR):
    Gv = G if Gv is None else Gv
    kv = k if kv is None else kv
    a = (1 - course.g(z)) * (1 + p * surv(z, Gv, kv))
    return a, course.A(z, surv(z, G, k))


def force(R0, G, p=0.0, Gv=None, course=SIR):
    """F = R0 i*; positive iff the endemic state exists."""
    Gv = G if Gv is None else Gv
    return (R0 - 1 - p * Gv) / (course.L + 1 + G)


def grid(G, n=2500):
    # resolves the oscillation of exp(-iwG) up to w = 60/G, log-spaced beyond
    lin = np.linspace(0, 60 / G, n)
    return np.concatenate([lin, np.geomspace(60 / G, 2e4, 3 * n)[1:]])


def unstable(R0, G, k, p=0.0, Gv=None, kv=None, course=SIR, w=None):
    """Number of roots with positive real part; -1 if no endemic state."""
    F = force(R0, G, p, Gv, course)
    if F <= 0:
        return -1
    w = grid(max(G, Gv or 0)) if w is None else w
    a, b = parts(1j * w, G, k, p, Gv, kv, course)
    h = a + F * b
    turn = np.angle(h[1:] / h[:-1]).sum()
    return int(round(-turn / np.pi))


def crossings(G, k, p=0.0, Gv=None, kv=None, course=SIR, w=None):
    """All (F, w) with a root iw: F = -a/b must be real and positive."""
    w = grid(max(G, Gv or 0))[1:] if w is None else w
    a, b = parts(1j * w, G, k, p, Gv, kv, course)
    q = -a / b
    j = np.where(np.sign(q.imag[1:]) * np.sign(q.imag[:-1]) < 0)[0]
    t = q.imag[j] / (q.imag[j] - q.imag[j + 1])
    F = q.real[j] + t * (q.real[j + 1] - q.real[j])
    om = w[j] + t * (w[j + 1] - w[j])
    ok = F > 0
    o = np.argsort(F[ok])
    return F[ok][o], om[ok][o]


def window(G, k, **kw):
    """(lowest, highest) F with a purely imaginary root, or None."""
    F, om = crossings(G, k, **kw)
    return None if len(F) == 0 else (F[0], F[-1], om[0], om[-1])


def cv_max(R0, G, p=0.0, course=SIR, cvv=None, Gv=None, lo=0.02, hi=0.9999):
    """Largest CV of the immunity duration with an unstable endemic state
    (0 if stable even for CV = lo).  cvv: CV of the vaccine protection, None =
    same as natural."""
    def bad(c):
        return unstable(R0, G, c**-2, p, Gv, None if cvv is None else cvv**-2, course) > 0
    cs = np.geomspace(lo, hi, 40)
    u = [bad(c) for c in cs]
    if not any(u):
        return 0.0
    j = max(i for i, x in enumerate(u) if x)
    if j == len(cs) - 1:
        return hi
    a, b = cs[j], cs[j + 1]
    for _ in range(18):
        m = (a + b) / 2
        a, b = (m, b) if bad(m) else (a, m)
    return a


# ---- vaccination type B (everybody not infected, clock restarts), course SIR ----
def force_B(R0, G, k, p):
    Q0 = surv(np.array([p + 0j]), G, k)[0].real
    return R0 * (1 - p * Q0 - 1 / R0) / (1 + (1 - p) * Q0)


def unstable_B(R0, G, k, p, w=None):
    F = force_B(R0, G, k, p)
    if F <= 0:
        return -1
    z = 1j * (grid(G) if w is None else w)
    h = (z + F * (1 + (1 - p) * surv(z + p, G, k))) / (1 + z)
    return int(round(-np.angle(h[1:] / h[:-1]).sum() / np.pi))

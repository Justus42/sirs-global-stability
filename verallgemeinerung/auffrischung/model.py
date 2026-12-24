"""One city, waning protection, regular or irregular boosters. Time unit: day.

Every non-infected person carries a clock a = time since the last recovery or vaccination.
  V = time to the next vaccination, drawn anew at each recovery or vaccination (Gamma, mean M, CV cv)
Vaccination ignores the protection status and resets the clock. Infected people are not vaccinated.
P(a) is a falling curve (survival function of a Gamma variable with mean T and CV cx), read in one of two ways:
  leaky=False  all-or-nothing: protection lasts a random time X with P(X > a) = P(a)
  leaky=True   gradual: everybody has susceptibility 1 - P(a) at clock a
Equilibrium and characteristic function H are derived in SATZ.md, section 2. The zeros of H in Re z > 0 are
counted with the argument principle, the leading zero is polished with Newton's method.
"""
import numpy as np
from scipy.optimize import brentq
from scipy.signal import lfilter
from scipy.special import gammaincc
from scipy.fft import rfft, irfft

YEAR = 365.0


def survival(grid, mean, cv):
    """P(Gamma(mean, cv) > grid); mean = inf means never."""
    if not np.isfinite(mean):
        return np.ones_like(grid)
    k = 1.0 / cv ** 2
    return gammaincc(k, grid * k / mean)


class City:
    """Fixed biology; vaccination policy is set by (M, cv)."""

    def __init__(self, R0, T, cx, infectious=7.0, h=0.5, cv=1.0, amax=None, leaky=False):
        self.R0, self.T, self.cx, self.D_I, self.h, self.cv = R0, T, cx, infectious, h, cv
        self.gamma = 1.0 / infectious
        self.beta = R0 * self.gamma
        self.leaky = leaky
        if amax is None:
            amax = 16384 * 0.5
        self.n = int(round(amax / h))
        self.edge = np.arange(self.n + 1) * h
        self.mid = self.edge[:-1] + h / 2
        self.Pe = survival(self.edge, T, cx)
        self.P = survival(self.mid, T, cx)

    # --- building blocks on the midpoint grid
    def Q(self, F):
        """(everybody, susceptible weight) at clock a, per restart and without vaccination"""
        h = self.h
        if self.leaky:
            sig = 1 - self.P
            E = np.exp(-F * (np.cumsum(sig) - sig / 2) * h)
            return E, sig * E
        dP = self.Pe[:-1] - self.Pe[1:]
        e = np.exp(-F * h)
        Qe = lfilter([0, np.exp(-F * h / 2)], [1, -e], np.append(dP, 0.0))
        q = Qe[:-1] * np.exp(-F * h / 2) + 0.5 * dP
        return self.P + q, q

    def G(self, M):
        return survival(self.mid, M, self.cv)

    def dfe(self, M):
        """mean susceptible share without infection"""
        G = self.G(M)
        return 1 - (G * self.P).sum() / G.sum()

    def equilibrium(self, M):
        """returns dict or None if infection dies out"""
        G = self.G(M)
        if np.isfinite(M) and self.R0 * (1 - (G * self.P).sum() / G.sum()) <= 1 + 1e-9:
            return None
        h = self.h

        def parts(F):
            E, Q = self.Q(F)
            SQ = (G * Q).sum() * h
            allm = (G * E).sum() * h
            if not np.isfinite(M):       # add the exponential tail beyond the grid
                SQ += Q[-1] / F
                allm += Q[-1] / F
            B = 1 / (self.R0 * SQ)
            return B, B * allm

        f = lambda F: F / self.beta + parts(F)[1] - 1
        lo, hi = 1e-9, self.beta
        if f(lo) >= 0:
            return None
        F = brentq(f, lo, hi, xtol=1e-15, rtol=1e-13)
        B = parts(F)[0]
        y = F / self.beta
        return dict(M=M, F=F, B=B, y=y, doses=B - self.gamma * y)

    def for_doses(self, D):
        """interval M such that D vaccinations per person and day are given in the endemic state"""
        if D == 0:
            return self.equilibrium(np.inf)
        f = lambda M: (lambda e: 1 / M - D if e is None else e["doses"] - D)(self.equilibrium(M))
        lo, hi = 0.2 / D, 1.0 / D
        while f(lo) < 0:
            lo /= 2
        while f(hi) > 0:
            hi *= 1.5
            if hi > 60 / D:
                return None
        M = brentq(f, lo, hi, xtol=1e-6)
        e = self.equilibrium(M)
        return e

    # --- stability
    def kernels(self, eq):
        F, M = eq["F"], eq["M"]
        G, (E, Q) = self.G(M), self.Q(F)
        n, h = self.n, self.h
        N = 2 * n
        lag = np.arange(n) * h

        def corr(u, w):                 # int u(s) w(s + v) ds at lag v = j h
            return irfft(np.conj(rfft(u, N)) * rfft(w, N), N)[:n] * h
        if self.leaky:
            sig = 1 - self.P
            K1, K2 = corr(sig, G * E), corr(sig, G * Q)
        else:
            K1 = K2 = corr(Q, G) * np.exp(-F * lag)
        return G * E, G * Q, K1, K2

    def H_factory(self, eq):
        A, S, K1, K2 = self.kernels(eq)
        F, B, b = eq["F"], eq["B"], self.beta
        h = self.h
        w = np.ones(self.n) * h
        w[0] = h / 2
        K1, K2 = K1 * w, K2 * w

        def combine(z, LA, LS, L1, L2):
            return (z + F * b * B * L2) * LA + F * LS * (1 - b * B * L1)

        def H(z):
            LA = (A * np.exp(-z * self.mid)).sum() * h
            LS = (S * np.exp(-z * self.mid)).sum() * h
            el = np.exp(-z * np.arange(self.n) * h)
            return combine(z, LA, LS, (K1 * el).sum(), (K2 * el).sum())

        def on_axis(pad):
            N = pad
            om = 2 * np.pi * np.arange(N // 2 + 1) / (N * h)
            ph = np.exp(-0.5j * om * h)
            LA, LS = rfft(A, N) * ph * h, rfft(S, N) * ph * h
            return om, combine(1j * om, LA, LS, rfft(K1, N), rfft(K2, N))
        return H, on_axis

    def stability(self, eq, pad=2 ** 18, want_root=True):
        """(number of zeros with Re z > 0, leading zero z = growth + i omega per day)"""
        H, on_axis = self.H_factory(eq)
        om, val = on_axis(pad)
        cut = om < 1.0                      # beyond this |H - 1| is small; the zero count is compared with eigenvalues in checks.py
        om, val = om[cut], val[cut]
        turn = np.angle(val[1:] / val[:-1]).sum() + (0 - np.angle(val[-1]))
        nz = -turn / np.pi
        if not want_root:
            return nz, None
        a = np.abs(val)
        idx = np.where((a[1:-1] < a[:-2]) & (a[1:-1] < a[2:]))[0] + 1
        idx = idx[np.argsort(a[idx])][:12]
        roots = []
        for i in idx:
            z = 1j * om[i]
            for _ in range(40):
                d = 1e-7
                Hz = H(z)
                step = Hz / ((H(z + d) - H(z - d)) / (2 * d))
                if abs(step) > 0.01:
                    step *= 0.01 / abs(step)
                z -= step
                if abs(step) < 1e-13:
                    break
            if abs(H(z)) < 1e-8 and z.imag > 1e-5:
                roots.append(z)
        lead = max(roots, key=lambda r: r.real) if roots else None
        return nz, lead

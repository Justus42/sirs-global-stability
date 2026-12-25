"""Own program for the booster model, written from the text of SATZ.md, sections 1 and 2 only.
Time unit: mean infectious period (gamma = 1). F is the force of infection at equilibrium.
The linearisation is NOT taken from formula (2): the perturbed clock density is integrated along clock time."""
import numpy as np
from scipy.stats import gamma as Gam
from scipy.optimize import brentq


class Curve:
    """Protection curve: P(a) for a Gamma-distributed duration with mean T and coefficient of variation cx, or any callable."""
    def __init__(s, T=None, cx=None, func=None):
        s.f = func if func else (lambda a: Gam.sf(a, 1 / cx**2, scale=T * cx**2))

    def __call__(s, a):
        return s.f(a)


def waiting(cv):
    """Survival function of the interval with mean 1; cv = 0 is the fixed interval."""
    if cv == 0: return None
    k = 1 / cv**2
    return lambda x: Gam.sf(x, k, scale=1 / k)


class City:
    def __init__(s, P, cv, gradual=False, R0=2.0, gamma=1.0, n=4000):
        s.P, s.cv, s.grad, s.R0, s.g, s.n, s.W = P, cv, gradual, R0, gamma, n, waiting(cv)
        s.beta = R0 * gamma

    def grid(s, F, M):
        if s.cv == 0: top = M
        else:
            top = M * (1 + 7 * s.cv) if s.cv < .4 else M * 24 * max(s.cv, .5)
        a = np.linspace(0, top, s.n + 1)
        G = np.ones_like(a) if s.cv == 0 else s.W(a / M)
        return a, G

    def EQ(s, F, a):
        h = a[1] - a[0]; p = s.P(a)
        if s.grad:
            sig = 1 - p
            I = np.concatenate([[0], np.cumsum((sig[1:] + sig[:-1]) / 2) * h])
            E = np.exp(-F * I); return E, sig * E
        # Q' = -P' - F Q : integrate the variation of constants, Q = (1-P) - F int e^{-F(a-u)} (1-P)(u) du
        sig = 1 - p; q = np.empty_like(a); J = 0.0; r = np.exp(-F * h); q[0] = 0
        x = F * h
        w1 = 1 - (1 - r) / x if x > 1e-6 else x / 2          # exact for piecewise linear 1-P
        w0 = (1 - r) - w1
        from scipy.signal import lfilter
        inc = np.concatenate([[0], w0 * sig[:-1] + w1 * sig[1:]])
        J = lfilter([1], [1, -r], inc)
        q = np.maximum(sig - J, 0)
        return p + q, q

    def ints(s, F, M):
        a, G = s.grid(F, M); E, Q = s.EQ(F, a)
        if s.cv >= .4:                                          # cut the empty tail and use the points where people are
            for _ in range(2):
                j = np.nonzero(G * E > 1e-12)[0][-1] + 1
                if j < .8 * s.n: a = np.linspace(0, a[j], s.n + 1); G = s.W(a / M); E, Q = s.EQ(F, a)
        h = a[1] - a[0]
        tz = lambda f: h * (f.sum() - (f[0] + f[-1]) / 2)
        return a, G, E, Q, tz(G * E), tz(G * Q)

    def e_l(s, F, M):
        "e = share of restarts that end by a dose, l = mean time from restart to the next event"
        a, G, E, Q, iE, _ = s.ints(F, M)
        return (E[-1] if s.cv == 0 else ((E[1:] + E[:-1]) / 2 * (G[:-1] - G[1:])).sum()), iE

    # equilibrium with given interval M : (1 - F/beta) int GQ / int GE = 1/R0
    def level(s, F, M):
        *_, e, q = s.ints(F, M); return (1 - F / s.beta) * q / e

    def eq_interval(s, M, lo=1e-7):
        f = lambda x: s.level(np.exp(x), M) - 1 / s.R0
        if f(np.log(lo * s.beta)) <= 0: return None
        F = np.exp(brentq(f, np.log(lo * s.beta), np.log(s.beta * .999999), xtol=1e-12))
        return s.pack(F, M)

    def pack(s, F, M):
        a, G, E, Q, iE, iQ = s.ints(F, M); y = F / s.beta; B = (1 - y) / iE
        return dict(F=F, M=M, y=y, B=B, D=B * (1 - F * iQ), S=B * iQ)

    # equilibrium with given doses D per person and time
    def scale(s, F, D):
        def f(x):
            e, iE = s.e_l(F, np.exp(x))
            return e * (1 + D / s.g) - D / s.g - D * iE
        return np.exp(brentq(f, np.log(1e-2 / D), np.log(60 / D + 60 / F), xtol=1e-11))

    def S_of(s, F, D):
        M = s.scale(F, D); e, _ = s.e_l(F, M)
        return D * (1 - e) / (e * F), M

    def eq_doses(s, D, lo=1e-6):
        f = lambda x: s.S_of(np.exp(x), D)[0] - 1 / s.R0
        if f(np.log(lo * s.beta)) <= 0: return None
        F = np.exp(brentq(f, np.log(lo * s.beta), np.log(s.beta - s.g), xtol=1e-10))
        return s.pack(F, s.scale(F, D))

    # characteristic determinant. Unknowns b (restarts) and delta (infected).
    def det(s, eq, z):
        z = np.atleast_1d(np.asarray(z, complex)); F, M, B = eq["F"], eq["M"], eq["B"]
        a, G, E, Q, iE, iQ = s.ints(F, M); h = a[1] - a[0]; sig = 1 - s.P(a)
        k = (G * E > 1e-13) | (a < M); N = np.nonzero(k)[0][-1]
        # clock density of the perturbation divided by G: m' = -(z + F w) m - beta B * (what is infected at rate 1)
        src = B * Q                                             # susceptible weight in both readings
        rate = sig if s.grad else np.ones_like(a)
        LE = np.zeros_like(z); LQ = np.zeros_like(z); X1 = np.zeros_like(z); X2 = np.zeros_like(z)
        m = np.zeros_like(z); ez = np.exp(-z * h); q = np.ones_like(z)
        for j in range(N + 1):
            w = h * (0.5 if j in (0, N) else 1.0)
            LE += w * G[j] * E[j] * q; LQ += w * G[j] * Q[j] * q
            X1 += w * G[j] * m; X2 += w * G[j] * m * (sig[j] if s.grad else 1)
            if j < N:
                st = ez * np.exp(-F * h * (rate[j] + rate[j + 1]) / 2)
                m = st * (m - h / 2 * s.beta * src[j]) - h / 2 * s.beta * src[j + 1]
                q = q * ez
        # b LE + delta X1 = -delta ;  z delta = F (b LQ + delta X2)
        return LE * (z - F * X2) + F * LQ * (1 + X1)

    def unstable(s, eq, dens=1.0, full=False):
        F, M = eq["F"], eq["M"]; w0 = np.sqrt(F * s.g)
        dw = min(w0 / 40, 2 * np.pi / M / 30) / dens; W = max(12 * w0, 6 * 2 * np.pi / M)
        W = np.ceil(W * M / (2 * np.pi)) * 2 * np.pi / M if s.cv == 0 else W
        w = np.concatenate([[0], np.arange(.5, W / dw) * dw, [W]]); H = s.det(eq, 1j * w)
        for _ in range(8):                                      # refine where the angle jumps
            d = np.angle(H[1:] / H[:-1]); bad = np.abs(d) > .4
            if not bad.any(): break
            v = ((w[1:] + w[:-1]) / 2)[bad]; Hv = s.det(eq, 1j * v)
            o = np.argsort(np.concatenate([w, v])); w = np.concatenate([w, v])[o]; H = np.concatenate([H, Hv])[o]
        d = np.angle(H[1:] / H[:-1]); n = -d.sum() / np.pi
        return (n, np.abs(d).max(), np.abs(H).min()) if full else round(n)

    def roots(s, eq, z0, it=12):
        "Newton for many starts at once"
        z = np.array(z0, complex)
        for _ in range(it):
            e = 1e-6 * np.abs(z); f = s.det(eq, np.concatenate([z, z + e, z - e])).reshape(3, -1); z = z - f[0] * 2 * e / (f[1] - f[2])
        return z

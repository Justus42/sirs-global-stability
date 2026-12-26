"""Clock restarted by infection, gradual loss, limit of very short infection: zeros of the limit kernel khat (SATZ.md, section 4).
sigma(a) = q + (1 - q) P(X < a), X Gamma(mean theta, cv ct). Interval V Gamma(mean 1, cv). Time unit = mean interval.
Table 1: largest growth rate over theta in {0.3, 0.5, 0.7, 0.9, 1.1} (per interval; positive = waves for every short infection).
Table 2: random boosters at a constant rate, or none: random search with local ascent for zeros of khat in Re z >= 0
(sigma with up to three ramps, with or without remainder, F between 0.007 and 55)."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import warnings
import numpy as np
from multiprocessing import Pool
from scipy.fft import rfft, irfft
from calendar_kernel import newton, surv


warnings.filterwarnings("ignore", category=RuntimeWarning)


def corr(u, w, h):
    n = len(u)
    return irfft(np.conj(rfft(u, 2 * n)) * rfft(w, 2 * n), 2 * n)[:n] * h


def growth(a, s, G, F):
    n = len(a); h = a[1] - a[0]
    m = G * np.exp(-F * (np.cumsum(s) - s / 2) * h)
    f = s * m
    w = np.full(n, h); w[0] = h / 2
    K1, K2 = corr(s, m, h) * w, corr(s, f, h) * w
    lag = np.arange(n) * h
    def Z(z):
        e, l = np.exp(-z * a), np.exp(-z * lag)
        return ((K2 * l).sum() - (K1 * l).sum() * (f * e).sum() / (m * e).sum()) * (1 + z) / (K2[0] / (h / 2))
    N = 2 ** 15; om = 2 * np.pi * np.arange(N // 2 + 1) / (N * h); sh = np.exp(-.5j * om * h)
    ab = np.abs((rfft(K2, N) - rfft(K1, N) * rfft(f, N) / rfft(m, N)) * (1 + 1j * om))[om < 40]
    i = np.where((ab[1:-1] < ab[:-2]) & (ab[1:-1] < ab[2:]))[0] + 1
    best = (-9., 0.)
    for j in i[np.argsort(ab[i])][:4]:
        z = newton(Z, 1j * om[j])
        if z is not None and .05 < z.imag < 40 and z.real > best[0]:
            best = z.real, z.imag
    return best


def cell(x):
    cv, ct, F, q, n = x
    best = (-9., 0., 0.)
    for th in (.3, .5, .7, .9, 1.1):
        amax = 1 + 9 * cv; h = amax / n; a = (np.arange(n) + .5) * h
        g = growth(a, q + (1 - q) * (1 - surv(a, th, ct)), surv(a, 1., cv), F)
        best = max(best, (*g, th))
    return best


R0MAX = np.inf


def biology(x, n):
    """x: 3 log positions, 3 log weights, 3 log cv, remainder flag, log F, log nu; nu = 0 if x[11] < -4"""
    hg = np.exp(np.append(x[3:6], 0)); hg /= hg.sum()
    pos, cv = np.exp(x[:3]), np.clip(np.exp(x[6:9]), .04, 1.5)
    F = np.exp(np.clip(x[10], -5, 4)); nu = np.exp(min(x[11], 3)) if x[11] > -4 else 0.
    q0 = hg[3] if x[9] > 0 else 0.
    amax = (pos * (1 + 5 * cv)).max() + 16 / (F + nu)
    amax = min(amax, 16 / nu) if nu else amax
    a = (np.arange(n) + .5) * amax / n
    s = q0 + sum(q * (1 - surv(a, m, c)) for m, q, c in zip(pos, hg, cv))
    if x[9] <= 0:
        s = s / (1 - hg[3])
    return a, s, np.exp(-nu * a), F, nu


def random_boosters(x, n):
    a, s, G, F, nu = biology(x, n)
    if s[-1] - s[0] < .1:
        return -9., 0.
    m = G * np.exp(-F * (np.cumsum(s) - s / 2) * (a[1] - a[0]))
    if m.sum() / (s * m).sum() > R0MAX:                # R0 = 1 / mean susceptibility
        return -9., 0.
    return growth(a, s, G, F)


def attack(job):
    global R0MAX
    seed, R0MAX = job
    r = np.random.default_rng(seed)
    st = lambda: np.concatenate([r.uniform(-2, .5, 3), r.normal(0, 1.5, 3), r.uniform(-3.2, 0, 3), [r.choice([-1, 1])], [r.uniform(-4, 4)], [r.uniform(-8, 2)]])
    x = max((st() for _ in range(10)), key=lambda p: random_boosters(p, 1500)[0]); b = random_boosters(x, 1500); size = .5
    for _ in range(100):
        y = x + (r.random(12) < .35) * r.normal(0, size, 12); y[9] = x[9]; y[:3] = np.clip(y[:3], -3, 1.5)
        q = random_boosters(y, 1500)
        if q[0] > b[0]:
            x, b = y, q; size = min(1, size * 1.3)
        else:
            size = max(.03, size * .95)
    return b, random_boosters(x, 6000), random_boosters(x, 12000), x


if __name__ == "__main__":
    print(__doc__)
    with Pool(4) as P:
        qs = (0., .1, .2, .3, .5)
        X = [(cv, ct, F, q, 2400) for cv in (.1, .2, .3, .5) for ct in (.1, .25, .45) for F in (.1, 1., 3.) for q in qs]
        R = P.map(cell, X, chunksize=2)
        print("\nTable 1: growth per interval @theta (period in intervals)\n%-22s" % "cv   ct   F" + "".join(("q=%g" % q).center(20) for q in qs))
        for i in range(0, len(X), len(qs)):
            print("%-4g %-4g %-4g        " % X[i][:3] + "".join(("%+.2f @%.1f (%.2f)" % (r[0], r[2], 2 * np.pi / r[1]) if r[1] else "none found").center(20) for r in R[i:i + len(qs)]))
        res = {lim: sorted(P.map(attack, [(i, lim) for i in range(40)], chunksize=1), key=lambda r: -r[2][0]) for lim in (np.inf, 10.)}
    for lim, S in res.items():
        print("\nTable 2, R0 up to %g: 40 runs, about 4400 cases; best cases with Re z > 0 on the finest grid: %d. Five best:" % (lim, sum(r[2][0] > 0 for r in S)))
        for b, f, g, x in S[:5]:
            a, s, G, F, nu = biology(x, 12000)
            m = G * np.exp(-F * (np.cumsum(s) - s / 2) * (a[1] - a[0]))
            print("  n=1500 %+.4f (%.2f)  n=6000 %+.4f (%.2f)  n=12000 %+.4f (%.2f) | R0 %.1f F %.3g, booster rate %.3g, sigma at clock 0, .25, .5, 1, 2, 4: %s" % (*b, *f, *g, m.sum() / (s * m).sum(), F, nu, np.round(np.interp([0, .25, .5, 1, 2, 4], a, s), 2)))

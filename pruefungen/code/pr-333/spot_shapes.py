"""Floating point spot check of the section 'Wo liegt die Grenze?' in BERICHT.md: number of zeros of Delta with Re z > 0 by the
winding number on the imaginary axis (the author searches zeros by Newton's method).  Infectivity ~ exp(-t), recovery Exp(1)."""
import numpy as np
from multiprocessing import Pool
from scipy.signal import lfilter
from scipy.optimize import brentq
def count(gam, a0, X0, R0):
    """gam(x): susceptibility at time x after recovery; a0: mean of int(1-gam); X0: where gam is 1 (or nearly)"""
    F0 = (R0 - 1) / (1 + a0); h = .025; x = np.arange(int((X0 + 30 / F0) / h) + 1) * h; g = gam(x)
    ig = np.concatenate([[0], np.cumsum((g[1:] + g[:-1]) / 2 * h)]); tw = np.full(len(x), h); tw[0] = h / 2
    F = brentq(lambda F: F * (1 + (tw * np.exp(-F * ig)).sum()) - R0, 1e-7, 50); G = np.exp(-F * ig) * tw
    om = np.concatenate([np.linspace(1e-4, 1, 400), np.linspace(1, 6, 250)[1:]]); D = []
    for z in 1j * om:
        q = np.exp(-z * h); u = np.concatenate([[0], h / 2 * (g[1:] + q * g[:-1])]); J = lfilter([1], [1, -q], u)
        f = 1 / (1 + z); Gh = (1 - f) / z + f * (G * np.exp(-z * x)).sum(); D.append((z + F) * (Gh - F * f * (G * J).sum()))
    D = np.array(D); s = np.angle(D[1:] / D[:-1]); assert np.abs(s).max() < 1.2, np.abs(s).max()
    return (2 * np.angle(D[-1]) - 2 * s.sum()) / (2 * np.pi)
R = (1.5, 2, 3, 5); step = lambda s: np.clip(s, 0, 1)**3 * (10 - 15 * np.clip(s, 0, 1) + 6 * np.clip(s, 0, 1)**2)
mk = {"linear": lambda T: (lambda x: np.minimum(x / (2 * T), 1), 2 * T), "square": lambda T: (lambda x: np.minimum(x / (1.5 * T), 1)**2, 1.5 * T),
      "exponential": lambda T: (lambda x: 1 - np.exp(-x / T), 3 * T), "s-shaped over [0,2T]": lambda T: (lambda x: step(x / (2 * T)), 2 * T)}
def job(a): g, X = mk[a[0]](a[1]); return a, count(g, a[1], X, a[2])
def pop(T, cv):
    F = 1 / (1 + T); n = 1 / cv**2; z = 1j * np.linspace(1e-4, 8, 40000); D = 1 + F * (1 - (1 + z * T / n)**(-n) / (1 + z)) / z - 1 / (1 + z)
    return round((2 * np.angle(D[-1]) - 2 * np.angle(D[1:] / D[:-1]).sum()) / (2 * np.pi), 2)
if __name__ == "__main__":
    jobs = [(n, T, r) for T in (50, 20, 5) for n in ("linear", "square", "exponential") for r in R] + [("s-shaped over [0,2T]", 20, 2)]
    with Pool(4) as p: res = dict(p.map(job, jobs, chunksize=1))
    for n in mk:
        for T in (5, 20, 50):
            v = ["R0=%s: %d (%.3f)" % (r, round(c), c) for (m, t, r), c in res.items() if (m, t) == (n, T)]
            if v: print("%-21s T=%2d  zeros with Re z > 0:  " % (n, T), "  ".join(v))
    print("loss at once, Gamma distributed time, R0=2: T=10 cv .22/.24:", pop(10, .22), pop(10, .24), "  T=20 cv .36/.38:", pop(20, .36), pop(20, .38))

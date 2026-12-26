"""Booster dates that infection does not move: exact calendar, period M, cohorts evenly spread, gradual loss sigma.
k(c) = int_0^{M-c} (E sigma)(a) [1 + F IU(M-c-a)] [u(a,c) - U(c)] da   (SATZ.md, section 5), where
E(a) = exp(-F int sigma), U(c) = u(0,c) = mean susceptibility at time c after a fresh booster or infection,
u(a,c) = the same for somebody who had clock a, IU = int U. Characteristic equation for infectious period 1/gamma, up to
relative errors of order 1/(gamma M):  z + F beta khat(z) + F beta z/(gamma+z) V(z) = 0, V = transform of S(c) U(c),
S(c) = int_0^{M-c} (E sigma)(a) [1 + F IU(M-c-a)] da.
Usage: calendar_kernel.py attack   random search with local ascent for zeros of khat in Re z >= 0 (gradual loss, up to
three steep ramps, remainder q of susceptibility from the start, any force of infection F M between 0.003 and 12,
R0 up to 10)."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import sys
import numpy as np
from multiprocessing import Pool
from scipy.fft import rfft
from scipy.linalg import toeplitz
from scipy.special import gammaincc


def surv(a, mean, cv):
    return gammaincc(cv ** -2, a * cv ** -2 / mean)


def kernel(s, F, M=1.):
    """k, S*U on the grid c = 0, h, .., M; s = sigma on midpoints"""
    n = len(s); h = M / n
    E = np.exp(-F * (np.cumsum(s) - s / 2) * h)
    g = E * s
    ge = np.append(1.5 * g[0] - .5 * g[1], (g[1:] + g[:-1]) / 2)
    L = np.tril(toeplitz(ge, np.zeros(n))) * F * h
    L[np.arange(n), np.arange(n)] *= .5
    U = np.linalg.solve(np.eye(n) - L, g)
    ue = np.append(1.5 * U[0] - .5 * U[1], (U[1:] + U[:-1]) / 2)
    IU = np.append(0, np.cumsum(U) * h)
    gb = np.append((g[1:] + g[:-1]) / 2, g[-1])
    k, su = np.zeros(n + 1), np.zeros(n + 1)
    for j in range(n):
        m = n - j; i = np.arange(m)
        S = g[j:].copy()
        if j:
            S += F * h * np.convolve(gb[:m + j - 1], U[:j])[j - 1:j - 1 + m]
        S /= E[:m]
        wt = g[:m] * (1 + F * np.interp((m - i - .5) * h, np.arange(n + 1) * h, IU))
        k[j] = h * (wt * (S - ue[j])).sum()
        su[j] = h * wt.sum() * ue[j]
    return k / M, su / M


def newton(Z, z, tol=1e-9):
    for _ in range(50):
        d = 1e-5 * (1 + abs(z)); s = Z(z) / ((Z(z + d) - Z(z - d)) / (2 * d)); s *= min(1, .1 * (1 + abs(z)) / max(abs(s), 1e-300)); z -= s
        if abs(s) < tol * (1 + abs(z)):
            return z
    return None


def lead(k, M=1., wmax=40.):
    """zero of khat with the largest real part found from the smallest moduli on the axis (0 < Im z < wmax / M)"""
    n = len(k) - 1; h = M / n
    w = np.full(n + 1, h); w[[0, -1]] = h / 2
    N = 2 ** int(np.ceil(np.log2(n)) + 5)
    om = 2 * np.pi * np.arange(N // 2 + 1) / (N * h)
    ab = np.abs(rfft(k * w, N) * (1 + 1j * om * M)) / k[0]
    ab = ab[om * M < wmax * 1.1]
    i = np.where((ab[1:-1] < ab[:-2]) & (ab[1:-1] < ab[2:]))[0] + 1
    lag = np.arange(n + 1) * h
    Z = lambda z: (k * w * np.exp(-z * lag)).sum() * (1 + z * M) / k[0]
    best = (-9., 0.)
    for j in i[np.argsort(ab[i])][:4]:
        z = newton(Z, 1j * om[j])
        if z is not None and .05 < z.imag * M < wmax and z.real * M > best[0]:
            best = (z.real * M, z.imag * M)
    return best


def finite(s, F, M, gamma, R0):
    """leading root z of the characteristic equation above (per day), found from starting points along the axis"""
    k, su = kernel(s, F, M)
    n = len(s); h = M / n; w = np.full(n + 1, h); w[[0, -1]] = h / 2
    lag = np.arange(n + 1) * h; b = R0 * gamma
    def Z(z):
        e = np.exp(-z * lag) * w
        return z + F * b * ((k * e).sum() + z / (gamma + z) * (su * e).sum())
    Om = np.sqrt(F * b * k[0]); best = None
    for x in np.unique(np.concatenate([np.linspace(.3, 2, 18) * Om, np.arange(1, 9) * np.pi / M])):
        z = newton(Z, 1j * x)
        if z is not None and z.imag > .05 / M and (best is None or z.real > best.real):
            best = z
    return best


def sigma(p, n):
    a = (np.arange(n) + .5) / n
    hg = np.exp(np.append(p[3:6], 0)); hg /= hg.sum()
    cv = np.clip(np.exp(p[6:9]), .05, 1.5)
    s = hg[3] * (p[9] > 0) + sum(q * (1 - surv(a, x, c)) for x, q, c in zip(np.exp(p[:3]), hg, cv))
    return s, float(np.exp(np.clip(p[10], -6, 2.5)))


def value(p, n=400):
    s, F = sigma(p, n)
    if s[-1] - s[0] < .15 * s[-1]:              # nearly constant susceptibility: k is a small difference, not resolved
        return -9., 0.
    if F > 3:                                   # R0 = 1 / mean susceptibility, restricted to R0 <= 10
        E = np.exp(-F * (np.cumsum(s) - s / 2) / n)
        L = np.tril(toeplitz(E * s, np.zeros(n))) * F / n
        L[np.arange(n), np.arange(n)] *= .5
        if np.linalg.solve(np.eye(n) - L, E * s).mean() < .1:
            return -9., 0.
    return lead(kernel(s, F)[0])


def attack(seed):
    r = np.random.default_rng(seed)
    st = lambda: np.concatenate([r.uniform(-2.5, .3, 3), r.normal(0, 1.5, 3), r.uniform(-3, 0, 3), [r.choice([-1, 1])], [r.uniform(-6, 2.5)]])
    x = max((st() for _ in range(10)), key=lambda p: value(p)[0]); b = value(x); size = .5
    for _ in range(110):
        y = x + (r.random(11) < .4) * r.normal(0, size, 11); y[9] = x[9]; y[:3] = np.clip(y[:3], -4, 1.5)
        q = value(y)
        if q[0] > b[0]:
            x, b = y, q; size = min(1, size * 1.3)
        else:
            size = max(.03, size * .95)
    return b, value(x, 1600), x


def refine(a):
    x, n = a
    s, F = sigma(x, n)
    return lead(kernel(s, F)[0], wmax=12. if n > 1600 else 40.)


if __name__ == "__main__":
    print(__doc__)
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    with Pool(4) as p:
        R = p.map(attack, range(runs), chunksize=1)
        R.sort(key=lambda r: -r[1][0])
        top = [r for r in R if r[1][0] > -.03 and np.exp(min(r[2][10], 2.5)) > 3][:4]
        fine = p.map(refine, [(r[2], n) for r in top for n in (1600, 3200, 6400)], chunksize=1)
    print("runs %d, about %d cases; best cases with Re z > 0 on the grid n = 1600: %d" % (runs, 120 * runs, sum(r[1][0] > 0 for r in R)))
    print("grid check of the best cases with large F, Re z * M for n = 1600, 3200, 6400:")
    for j, r in enumerate(top):
        print("  F M = %.3g: " % np.exp(min(r[2][10], 2.5)) + " ".join("%.4f" % q[0] for q in fine[3 * j:3 * j + 3]))
    print("eight best (Re z * M, Im z * M):")
    for b, f, x in R[:8]:
        s, F = sigma(x, 9)
        print("  n=400 %.4f %.2f  n=1600 %.4f %.2f | F M = %.3g, sigma at 9 points %s" % (*b, *f, F, np.round(s, 2)))

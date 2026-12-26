"""Age: vaccination at an exact birthday or smeared around it, exponential loss of protection (rate w = 1/T).
Limit model of ../altersstruktur-lange-immunitaet/BEWEIS.md section 3 with vaccination; vaccinating the still protected has
no effect on the dynamics here (exponential loss). lambda(a) = J b(a), s' = -lambda s + w (1 - s) - vaccination,
H = infectivity contribution by age (contacts times survival), normalised so that int H b s = 1.
k(c) = int H(a+c) b(a+c) D(a,a+c) b(a) s(a) da, D = exp(-int (lambda + w + v)) times (1 - coverage) at a birthday passed.
Eigenvalues: z + gamma J khat(z) = 0. B = H(0)b(0)^2 + int H b (w b + b' s) (coverage cancels), kink of k at c = birthday age A1:
Delta = coverage H(A1) b(A1) b(0) exp(-int_0^A1 (lambda + w)). Prediction: exact birthday can be unstable in windows of the
infectious period only if Delta > B, smeared birthday is stable for short infection when B > 0 (statement C in SATZ.md).
Contacts here: constant susceptibility b = 1, H low in infancy (level H0), 10 at school age 6-15, 4 for adults, to 0 at 75."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from multiprocessing import Pool
from scipy.fft import rfft
from calendar_kernel import newton
n, W = 6000, 75.
h = W / n
a = (np.arange(n) + .5) * h


def contacts(H0):
    x = [0, 1, 5, 6, 15, 18, 70, 75]
    return np.interp(a, x, [H0, H0, 9, 10, 10, 4, 4, 0])


def model(T, J, H0, q, A1, width):
    """width = 0: exact birthday A1; else constant hazard on [A1 - width/2, A1 + width/2] with the same coverage"""
    w = 1 / T; H = contacts(H0)
    haz = np.full(n, J + w)
    j1 = int(round(A1 / h))
    if width:
        m = np.abs(a - A1) < width / 2
        haz[m] += -np.log(1 - q) / (m.sum() * h)
    cum = np.append(0, np.cumsum(haz) * h)
    logD = cum.copy()
    if not width:
        logD[j1 + 1:] += -np.log(1 - q)          # log at edges, birthday sits on the edge j1
    # s at midpoints: s' = -haz s + w
    s = np.empty(n); x = 1.
    for i in range(n):
        if not width and i == j1:
            x *= 1 - q
        e = np.exp(-haz[i] * h / 2); f = w / haz[i]
        s[i] = f + (x - f) * e; x = f + (s[i] - f) * e
    mid = np.cumsum(haz) * h - haz * h / 2 + (0 if width else -np.log(1 - q) * (a > A1))
    norm = (H * s).sum() * h; H = H / norm
    u, v = np.exp(np.minimum(mid, 600)) * s, H * np.exp(-mid)
    N = 2 * n
    k = np.fft.irfft(np.conj(np.fft.rfft(u, N)) * np.fft.rfft(v, N), N)[:n] * h
    B = H[0] + w * H.sum() * h
    De = 0 if width else q * np.interp(A1, a, H) * np.exp(-(J + w) * A1)
    return k, B, De, (H * s).sum() * h, 1 / norm


def scan(p):
    T, J, H0, q, A1, width = p
    k, B, De, _, scale = model(*p)
    lag = np.arange(n) * h; w = np.full(n, h); w[0] = h / 2
    out = []
    for days in np.geomspace(2, 40, 60):
        g = 365 / days
        Z = lambda z: z + g * J * (k * w * np.exp(-z * lag)).sum()
        z = newton(Z, 1j * np.sqrt(g * J * k[0]))
        if z is not None and z.imag > 0:
            out.append((days, z.real, 2 * np.pi / z.imag))
    bad = [o for o in out if o[1] > 0]
    top = max(out, key=lambda o: o[1])
    return p, B, De, k[0], len(bad), len(out), top


if __name__ == "__main__":
    print(__doc__)
    P0 = [(T, J, H0, .9, A1, wd) for T in (10., 30., 100., 1000.) for J in (.02, .1) for H0 in (.5, 2.) for A1 in (5., 10.) for wd in (0, 2.)]
    P0 += [(T, J, H0, 0., 5., 0) for T in (10., 30., 100., 1000.) for J in (.02, .1) for H0 in (.5, 2.)]          # no vaccination, same J
    print("T (yr), J per yr, H0, coverage, birthday, smear width | B, Delta (same units) | -B/(2 k(0)) | infectious periods 2-40 days (60 values) with growth | largest growth per yr at days, period")
    with Pool(4) as p:
        for r in p.map(scan, P0, chunksize=1):
            print("%-32s | %.4f %.4f %s | %+.3f | %2d of %d | %+.4f at %.1f d, %.2f yr" % (r[0], r[1], r[2], "Delta > B" if r[2] > r[1] else "         ", -r[1] / 2 / r[3], r[4], r[5], r[6][1], r[6][0], r[6][2]))

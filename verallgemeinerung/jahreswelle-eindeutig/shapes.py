"""One city, seasonal contact rate of ARBITRARY shape: how large must g/w be before the
T-periodic wave can lose stability?

Trick: choose the T-periodic force of infection lam(t) >= 0 freely.  The linear system
s' = -lam s + w r, i' = lam s - g i, r' = g i - w r has exactly one T-periodic solution, and
beta = lam / i is the contact rate that produces it.  So every lam is a legal season and no
fixed point has to be searched.  With v = d log i and p = -d s the linearisation is
v' = -(lam/i) p,  p' = -(lam + w) p + (lam s + w i) v.
Multipliers m satisfy m^2 - tr m + det = 0, 0 < det < 1, hence the wave is unstable iff
Fm = 1 + tr + det < 0 (period doubling) or Fp = 1 - tr + det < 0 (a second annual wave).
Fp is divided by 1 - det, otherwise T -> 0 looks like a minimum.
Units: w = 1, g = c.  Season = K segments, each an instantaneous pulse of strength z followed
by constant lam for a time d."""
import sys
from multiprocessing import Pool
import numpy as np
from numba import njit
from scipy.optimize import differential_evolution, minimize


@njit(cache=True)
def rhs(q, l, c, w):
    i, r = np.exp(q[0]), q[1]
    s = 1 - i - r
    A, B, D = -l / i, l * s + w * i, -(l + w)
    return np.array([l * s / i - c, c * i - w * r,
                     A * q[4], A * q[5], D * q[4] + B * q[2], D * q[5] + B * q[3]])


@njit(cache=True)
def run(x, l, c, w, d, res, ext):
    t = 0.0
    while t < d:
        i = np.exp(x[0]); s = 1 - i - x[1]
        h = min(1.0 / (res * (l * s / i + c + w + l + np.sqrt(l * (l * s + w * i) / i))), d - t)
        a1 = rhs(x, l, c, w); a2 = rhs(x + h / 2 * a1, l, c, w)
        a3 = rhs(x + h / 2 * a2, l, c, w); a4 = rhs(x + h * a3, l, c, w)
        x = x + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
        t += h
        if d - t < 1e-13 * d:
            break
        ext[0] = min(ext[0], np.exp(x[0])); ext[1] = max(ext[1], np.exp(x[0]))
    return x


@njit(cache=True)
def affine(M, l, c, d):
    n = int(d * (l + c + 1) * 6) + 4
    h = d / n
    def f(X):
        Y = np.empty_like(X)
        for k in range(3):
            one = 1.0 if k == 2 else 0.0
            Y[0, k] = l * (one - X[0, k] - X[1, k]) - c * X[0, k]
            Y[1, k] = c * X[0, k] - X[1, k]
        return Y
    for _ in range(n):
        a = f(M); b = f(M + h / 2 * a); e = f(M + h / 2 * b); g = f(M + h * e)
        M = M + h / 6 * (a + 2 * b + 2 * e + g)
    return M


@njit(cache=True)
def multipliers(z, l, d, c, res):
    """tr, det, min i, max i, and the periodic state just before the first pulse."""
    M = np.zeros((2, 3)); M[0, 0] = 1; M[1, 1] = 1
    det = 0.0
    for k in range(len(z)):
        e = np.exp(-z[k])
        for m in range(3):
            one = 1.0 if m == 2 else 0.0
            M[0, m] = (one - M[1, m]) - e * (one - M[0, m] - M[1, m])
        M = affine(M, l[k], c, d[k])
        det -= z[k] + (l[k] + 1) * d[k]
    a, b, dd, e = 1 - M[0, 0], -M[0, 1], -M[1, 0], 1 - M[1, 1]
    q = a * e - b * dd
    i = (e * M[0, 2] - b * M[1, 2]) / q
    r = (a * M[1, 2] - dd * M[0, 2]) / q
    x = np.array([np.log(i), r, 1.0, 0.0, 0.0, 1.0])
    ext = np.array([i, i])
    for k in range(len(z)):
        x = run(x, 1.0, 0.0, 0.0, z[k], res, ext)
        x = run(x, l[k], c, 1.0, d[k], res, ext)
    return x[2] + x[5], np.exp(det), ext[0], ext[1], i, r


def unpack(y):
    K = len(y) // 3
    y = np.clip(y, [-7] * K + [-9] * K + [-4] * K, [2.7] * K + [2.5] * K + [2.3] * K)
    return np.exp(y[:K]), np.exp(y[K:2 * K]), np.exp(y[2 * K:])


def value(y, c, sign, res=4.0):
    tr, det = multipliers(*unpack(y), c, res)[:2]
    F = 1 + tr + det if sign < 0 else (1 - tr + det) / (1 - det)
    return F if np.isfinite(F) else 9.0


def job(a):
    c, sign, K, seed, it = a
    b = [(-7, 2.7)] * K + [(-9, 2.5)] * K + [(-4, 2.3)] * K
    r = differential_evolution(value, b, args=(c, sign), seed=seed, maxiter=it, popsize=10,
                               tol=1e-9, polish=False)
    r = minimize(value, r.x, args=(c, sign), method="Nelder-Mead",
                 options=dict(maxiter=1500, xatol=1e-5, fatol=1e-9))
    z, l, d = unpack(r.x)
    o = multipliers(z, l, d, c, 16.0)
    return c, sign, K, r.fun, value(r.x, c, sign, 16.0), z, l, d, o


if __name__ == "__main__":
    np.set_printoptions(precision=4, suppress=True)
    it = int(sys.argv[1])
    jobs = [(float(c), s, K, sd, it) for s, cs in zip((-1, 1), sys.argv[2:4])
            for c in cs.split(",") for K in (2, 3) for sd in (1, 2)]
    with Pool(4) as p:
        out = p.map(job, jobs, chunksize=1)
    print("smallest value found; negative = annual wave unstable (1st value coarse, 2nd fine step)")
    for k in range(0, len(out), 2):
        c, s, K, F, G, z, l, d, o = min(out[k:k + 2], key=lambda u: u[3])
        print(f"{'doubling' if s < 0 else 'second annual'} g/w={c} K={K}: {F:.5f} / {G:.5f}  "
              f"T*w={d.sum():.3f}  i {o[2]:.2g}..{o[3]:.2g}  pulses {z} lam {l} lengths {d}")

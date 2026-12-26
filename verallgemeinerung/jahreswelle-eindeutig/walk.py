"""Global test for the cosine season: does ANY non-annual attractor survive at smaller g/w
than the local threshold of cosine.py?  Start from attractors of period k T found at large
g/w, then walk: change (c, R0, T) a little, restart from the old state, let it settle, accept
if the end state is still not T-periodic.  A second ANNUAL wave is not searched, see second.py."""
import sys, time
from multiprocessing import Pool
import numpy as np
from numba import njit


@njit(cache=True)
def go(u, r, R, c, eps, T, periods, keep):
    """Strobes the last `keep` periods."""
    out = np.empty((keep, 2))
    om = 2 * np.pi / T
    for k in range(periods):
        t = 0.0
        while t < T:
            i = np.exp(u); b = R * c * (1 + eps * np.cos(om * t)); bm = R * c * (1 + eps)
            h = min(T / 40, 0.35 / (bm * i + c * abs(R * (1 - i - r) - 1) * 0.5 + 1
                                   + np.sqrt(bm * i * (bm * max(1 - i - r, 0) + 1))), T - t)
            b2 = R * c * (1 + eps * np.cos(om * (t + h / 2)))
            b3 = R * c * (1 + eps * np.cos(om * (t + h)))
            a1 = b * (1 - i - r) - c; d1 = c * i - r
            i2 = np.exp(u + h / 2 * a1); r2 = r + h / 2 * d1
            a2 = b2 * (1 - i2 - r2) - c; d2 = c * i2 - r2
            i3 = np.exp(u + h / 2 * a2); r3 = r + h / 2 * d2
            a3 = b2 * (1 - i3 - r3) - c; d3 = c * i3 - r3
            i4 = np.exp(u + h * a3); r4 = r + h * d3
            a4 = b3 * (1 - i4 - r4) - c; d4 = c * i4 - r4
            u += h / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
            r += h / 6 * (d1 + 2 * d2 + 2 * d3 + d4)
            t += h
            if T - t < 1e-12 * T:
                break
        if k >= periods - keep:
            out[k - periods + keep] = (u, r)
    return out


def period(o):
    """0 = nothing up to 12 found."""
    for k in range(1, 13):
        if np.max(np.abs(o[k:, 0] - o[:-k, 0])) < 1e-3:
            return k
    return 0


def spread(o):
    return np.ptp(o[:, 0])


def settle(u, r, R, c, eps, T):
    """Settled strobe, or None if annual.  Slowly fading oscillations are rejected by
    comparing the spread of two windows."""
    n = int(12 / T) + 60
    o = go(u, r, R, c, eps, T, n, 24)
    if not np.isfinite(o).all() or spread(o) < 0.01:
        return None
    o2 = go(o[-1, 0], o[-1, 1], R, c, eps, T, 2 * n, 24)
    if not np.isfinite(o2).all() or spread(o2) < max(0.01, 0.97 * spread(o)):
        return None
    return o2


def job(a):
    eps, seed, c0, sec, kmin = a
    g = np.random.default_rng(seed)
    end = time.time() + sec
    cur = None
    while cur is None and time.time() < end:
        R, T = 1 + np.exp(g.uniform(-3, 2)), np.exp(g.uniform(-4.5, 1))
        o = settle(g.uniform(-15, -1), g.uniform(0, .6), R, c0, eps, T)
        if o is not None and (period(o) >= kmin or period(o) == 0):
            cur = (c0, R, T, o)
    if cur is None:
        return eps, seed, None
    best, size = cur, 0.15
    while time.time() < end:
        c, R, T, o = cur
        z = g.normal(size=3) * size
        cn, Rn, Tn = c * np.exp(-abs(z[0])), 1 + (R - 1) * np.exp(z[1]), T * np.exp(z[2])
        q = settle(*o[-1], Rn, cn, eps, Tn)
        if q is not None and (kmin == 2 or period(q) != 2):
            cur = (cn, Rn, Tn, q); size = min(size * 1.3, 0.3)
            if cn < best[0]:
                best = cur
        else:
            size = max(size * 0.93, 0.004)
    return eps, seed, best


if __name__ == "__main__":
    sec = float(sys.argv[1])
    jobs = [(e, s, m / e + 30, sec, k) for e, m in ((1., 30), (.3, 15), (.1, 12), (.05, 12))
            for s, k in ((1, 2), (2, 2), (3, 3), (4, 3), (5, 3))]
    go(-3., .1, 2., 10., .1, 1., 2, 1)
    with Pool(4) as p:
        for (e, s, c0, _, k), (_, _, b) in zip(jobs, p.imap(job, jobs, chunksize=1)):
            if b is None:
                print(f"eps={e} seed={s} kmin={k}: no start found"); continue
            print(f"eps={e} seed={s} kmin={k}: lowest g/w={b[0]:.2f} eps*g/w={e*b[0]:.2f} R0={b[1]:.3f} "
                  f"T*w={b[2]:.3f} period={period(b[3])} spread(log i)={spread(b[3]):.2f} "
                  f"T0/T={2*np.pi/np.sqrt(b[0]*(b[1]-1))/b[2]:.2f}", flush=True)

"""Does the one-city rule eps*g/w <= 3 survive in a network with constant contacts W and season
1 + eps cos(2 pi t / T - phase_k)?  Hill climbing on the largest multiplier of the T-periodic wave
(only those with |angle| > 0.5 count: the others tend to 1 trivially for T -> 0 or weak coupling)
over W, the rates (g_k <= q w_k / eps, w_k free) and T (and phases, second mode)."""
import sys, time
from multiprocessing import Pool
import numpy as np
from numba import njit


@njit(cache=True)
def flow(X, W, g, w, ph, eps, T, periods, res):
    n = len(g); om = 2 * np.pi / T
    top = 0.
    for k in range(n):
        top = max(top, g[k] + w[k] + W[k].sum() * (1 + eps) * 0.4)
    N = int(T * top * res) + 60
    h = T / N

    def f(X, t):
        Y = np.empty_like(X)
        for k in range(n):
            F = 0.
            for l in range(n):
                F += W[k, l] * X[0, l]
            F *= 1 + eps * np.cos(om * t - ph[k])
            Y[0, k] = F * (1 - X[0, k] - X[1, k]) - g[k] * X[0, k]
            Y[1, k] = g[k] * X[0, k] - w[k] * X[1, k]
        return Y
    for p in range(periods):
        for q in range(N):
            t = q * h
            a = f(X, t); b = f(X + h / 2 * a, t + h / 2); c = f(X + h / 2 * b, t + h / 2)
            X = X + h / 6 * (a + 2 * b + 2 * c + f(X + h * c, t + h))
    return X


def radius(par, eps, q, mode):
    n = par["n"]; y = par["y"]
    w = np.exp(np.clip(y[:n], -2.5, 2.5)); g = q / eps * w * np.exp(-abs(y[n:2 * n]))
    T = np.exp(np.clip(y[2 * n], -3, 1.5)); R = 1 + np.exp(np.clip(y[2 * n + 1], -4, 2))
    ph = y[2 * n + 2:3 * n + 2] * mode
    W = np.exp(np.clip(y[3 * n + 2:].reshape(n, n), -7, 7))
    W *= R / max(abs(np.linalg.eigvals(W / g[:, None])))
    f = lambda X, p: flow(X, W, g, w, ph, eps, T, p, 2.5)
    X = np.vstack([np.full(n, .3) * w / g, np.full(n, .3)])
    X = f(X, int(25 / T) + 10)
    # Newton on the period map in (log I, R)
    z = np.concatenate([np.log(X[0]), X[1]])
    P = lambda z: (lambda Y: np.concatenate([np.log(Y[0]), Y[1]]))(f(np.vstack([np.exp(z[:n]), z[n:]]), 1))
    for _ in range(12):
        b = P(z); J = np.empty((2 * n, 2 * n))
        for k in range(2 * n):
            e = np.zeros(2 * n); e[k] = 1e-6
            J[:, k] = (P(z + e) - b) / 1e-6
        d = np.linalg.solve(np.eye(2 * n) - J, b - z)
        if not np.isfinite(d).all() or abs(d).max() > 4:
            return 0., None
        z = z + d
        if abs(d).max() < 1e-8:
            v = np.linalg.eigvals(J)
            m = max([abs(u) for u in v if abs(np.angle(u)) > .5] + [max(abs(v)) if max(abs(v)) > 1.001 else 0.])
            return m, (R, T, w, g, W, ph)
    return 0., None


def job(a):
    seed, eps, q, mode, n, sec = a
    rng = np.random.default_rng(seed); end = time.time() + sec
    N = 3 * n + 2 + n * n
    best = (0., None, None)
    while time.time() < end - sec * .7:
        y = rng.normal(size=N) * np.r_[np.ones(n), .3 * np.ones(n), 1, 1, 2 * np.ones(n), 2 * np.ones(n * n)]
        y[2 * n + 1] -= 1
        m, info = radius(dict(n=n, y=y), eps, q, mode)
        if m > best[0]: best = (m, y, info)
    size = .3
    while time.time() < end and best[1] is not None:
        y = best[1] + rng.normal(size=N) * size
        m, info = radius(dict(n=n, y=y), eps, q, mode)
        if m > best[0]: best = (m, y, info); size = min(size * 1.4, .6)
        else: size = max(size * .96, .01)
    return a, best


if __name__ == "__main__":
    np.set_printoptions(precision=3, suppress=True)
    sec = float(sys.argv[1])
    jobs = [(s, eps, q, mode, n, sec) for eps, q in ((.3, 5.6), (.3, 3.), (.1, 3.))
            for mode in (0, 1) for n in (2, 3) for s in (1, 2)]
    with Pool(4) as p:
        for a, (m, y, info) in p.imap(job, jobs, chunksize=1):
            print(f"seed={a[0]} eps={a[1]} eps*g/w<={a[2]} phases={'free' if a[3] else 'equal'} "
                  f"cities={a[4]}: largest multiplier found {m:.4f}"
                  + (f"  R0={info[0]:.3f} T={info[1]:.3f} w={info[2]} g={info[3]} W={info[4].ravel()} ph={info[5]}" if m > 1 else ""), flush=True)

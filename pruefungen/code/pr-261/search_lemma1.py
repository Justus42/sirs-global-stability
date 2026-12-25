"""Independent adversarial search against Lemma 1, inequality (5) and inequality (8) of PR 261.

Stages of a cohort: constant force of infection lam (possibly 0 or a near-pulse), constant rates
g <= c*w (also w = g = 0), sign sigma in [-1, 1].  Each stage is integrated with a matrix exponential
of the 6-dimensional system (s, i, r, j, rho, ...), i.e. NOT with the pulse formulas of the author.
Objectives, evaluated at the stage ends and at 3 interior points, all must stay >= 0 for c <= 2:
  F1 = (i - |j|)/i,   F2 = 2 s (i - j)/p^2 - 1 where p < 0,   F3 = (rP + 2is - P^2)/P^2 where p < 0.
Start near y = 0 (tiny first exposure) is part of the sampling.  Positive control: c > 2.
Floats only; the best hits are re-evaluated with mpmath at 60 digits.
"""
from multiprocessing import Pool

import mpmath as mp
import numpy as np
from numba import njit

SUB = 4


@njit(cache=True)
def stage(x, c, k):
    a, b, u, v, sg, m = x[6 * k], x[6 * k + 1], x[6 * k + 2], x[6 * k + 3], x[6 * k + 4], x[6 * k + 5]
    t = np.exp(min(max(a, -6.0), 2.0))
    z = np.exp(min(max(b, -9.0), 3.0)) if m > -0.3 else 0.0     # integral of lam over the stage
    w = np.exp(min(u, 2.0)) if u > -4 else 0.0
    g = c * w / (1 + np.exp(-3 * v))
    return z / t, g, w, np.tanh(3 * sg), t


@njit(cache=True)
def matrix(lam, g, w, sg):
    # y = (s, i, r, p, D, E) with D = i - j, E = i + j;  rho = p - j, j = (E - D)/2
    A = np.zeros((6, 6))
    A[0, 0], A[0, 2] = -lam, w
    A[1, 0], A[1, 1] = lam, -g
    A[2, 1], A[2, 2] = g, -w
    A[3, 0], A[3, 3], A[3, 5], A[3, 4] = lam * sg, -lam - w, w / 2, -w / 2
    A[4, 0], A[4, 3], A[4, 4] = lam * (1 - sg), lam, -g
    A[5, 0], A[5, 3], A[5, 5] = lam * (1 + sg), -lam, -g
    return A


@njit(cache=True)
def mul(A, B):
    C = np.zeros((6, 6))
    for a in range(6):
        for k in range(6):
            if A[a, k] != 0.0:
                for d in range(6):
                    C[a, d] += A[a, k] * B[k, d]
    return C


@njit(cache=True)
def expm(M):
    norm = 0.0
    for a in range(6):
        norm = max(norm, np.sum(np.abs(M[a])))
    q = 0
    while norm > 0.25:
        norm, q = norm / 2, q + 1
    M = M / 2.0 ** q
    P = np.eye(6)
    for k in range(10, 0, -1):                                  # Horner form of the Taylor sum
        P = np.eye(6) + mul(M, P) / k
    for _ in range(q):
        P = mul(P, P)
    return P


@njit(cache=True)
def values(y, which):
    s, i, r, p, D, E = y[0], y[1], y[2], y[3], y[4], y[5]
    if which == 0:
        return min(D, E) / i if i > 1e-7 else 1e9
    q, d = (p, D) if p < 0 else (-p, E)                         # symmetry sigma -> -sigma
    if q > -1e-5 or s < 1e-7:
        return 1e9
    if which == 1:
        return 2 * s * d / q ** 2 - 1
    return (-r * q + 2 * i * s - q * q) / q ** 2


@njit(cache=True)
def objective(x, c, which):
    y = np.zeros(6)
    y[0], best = 1.0, 1e9
    for k in range(len(x) // 6):
        lam, g, w, sg, t = stage(x, c, k)
        P = expm(matrix(lam, g, w, sg) * (t / SUB))
        for _ in range(SUB):
            z = np.zeros(6)
            for a in range(6):
                for d in range(6):
                    z[a] += P[a, d] * y[d]
            y = z
            best = min(best, values(y, which))
    return best


@njit(cache=True)
def climb(c, n, which, seed, starts, steps):
    np.random.seed(seed)
    B, X = 1e10, np.zeros(6 * n)
    for start in range(starts):
        x = np.random.normal(0, 1.3, 6 * n)
        if start % 2:
            x[1] = -8.0                                         # first exposure tiny: y near 0
        f, size = objective(x, c, which), 0.8
        for _ in range(steps):
            y = x.copy()
            if np.random.random() < 0.4:
                y += size * np.random.normal(0, 1, 6 * n)
            else:
                y[np.random.randint(6 * n)] += 3 * size * np.random.normal()
            fy = objective(y, c, which)
            if fy < f:
                x, f, size = y, fy, min(size * 1.3, 3.0)
            else:
                size = max(size * 0.98, 1e-4)
        if f < B:
            B, X = f, x
    return B, X


values_mp = values.py_func


def precise(x, c, n, which):
    mp.mp.dps = 60
    y = mp.matrix([1, 0, 0, 0, 0, 0])
    best = mp.mpf(10) ** 9
    for k in range(n):
        lam, g, w, sg, t = stage(x, c, k)
        P = mp.expm(mp.matrix(matrix(lam, g, w, sg).tolist()) * (mp.mpf(t) / SUB))
        for _ in range(SUB):
            y = P * y
            best = min(best, values_mp(list(y), which))
    return best


def job(a):
    c, n, which, seed = a
    B, X = climb(c, n, which, seed, 60, 3000)
    return c, n, which, seed, B, float(precise(X, c, n, which))


if __name__ == "__main__":
    climb(2.0, 2, 0, 1, 1, 2)
    jobs = [(c, n, wh, sd) for c in (4.0, 2.5, 2.2, 2.0, 1.0) for wh in (0, 1, 2) for n in (4, 7) for sd in (1, 2)]
    names = ("(i-|j|)/i", "2sD/p^2-1", "(5)/P^2")
    with Pool(4) as P:
        for c, n, wh, sd, b, pr in P.imap(job, jobs):
            print(f"c = {c:3}  stages {n}  seed {sd}  min {names[wh]:10} = {b:+.3e}   60 digits: {pr:+.3e}", flush=True)

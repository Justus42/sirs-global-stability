"""Adversarial float search against Lemma 1 of BEWEIS.md for cohorts that move between cities.

One cohort, K cities, n periods with constant rates.  Free in every period and city: duration, force of
infection, sign sigma in [-1, 1], g in [0, c w], w in [0, 1], moving rates.  The system for (s, i, r, j, rho)
is linear, so every period is one matrix exponential.  A hill climb minimises (i - |j|)/i.
Expected: >= 0 for c <= 2, negative for larger c.  mode "sick" lets the infected move at their own rates:
there the lemma is not claimed.  Right after a first weak exposure the ratio is trivially close to 0, so it is
only judged once every city has seen a cumulative force of 0.5.  Hint only, not a proof.
"""
from multiprocessing import Pool
import numpy as np
from scipy.linalg import expm


def value(x, K, n, c, mode):
    x = x.reshape(n, -1)
    v = np.zeros(5 * K)
    v[:K] = 1.0 / K
    best, seen = 1.0, 0.0
    for q in x:
        t = np.exp(np.clip(q[0], -5, 2.5))
        lam = np.exp(np.clip(2 * q[1:1 + K], -9, 5))
        sig = np.tanh(3 * q[1 + K:1 + 2 * K])
        w = 1 / (1 + np.exp(np.clip(-2 * q[1 + 2 * K:1 + 3 * K] - 2, -50, 50)))
        g = c * w / (1 + np.exp(np.clip(-2 * q[1 + 3 * K:1 + 4 * K] - 2, -50, 50)))
        m = np.exp(np.clip(2 * q[1 + 4 * K:1 + 4 * K + K * K], -9, 3)).reshape(K, K)
        ms = np.exp(np.clip(2 * q[1 + 4 * K + K * K:], -9, 3)).reshape(K, K) if mode == "sick" else m
        A = np.zeros((5 * K, 5 * K))
        S, I, R, Q, H = (slice(k * K, (k + 1) * K) for k in range(5))
        d = np.diag
        A[S, S], A[S, R] = -d(lam), d(w)
        A[I, S], A[I, I] = d(lam), -d(g)
        A[R, I], A[R, R] = d(g), -d(w)
        A[Q, S], A[Q, Q], A[Q, H] = d(lam * sig), -d(lam + g), -d(lam)
        A[H, Q], A[H, H] = d(g), -d(w)
        for B, mm in ((S, m), (I, ms), (R, m), (Q, ms), (H, m)):
            mm = mm - d(d(mm))
            A[B, B] += mm.T - d(mm.sum(1))
        if mode == "sick":      # ds = -(j + rho) is no longer a slave variable: carry it separately
            return value_sick(x, K, n, c)
        v = expm(A * t) @ v
        seen += t * lam.min()
        ok = v[I] > 1e-7
        if ok.any() and seen > 0.5:
            best = min(best, np.min((v[I][ok] - np.abs(v[Q][ok])) / v[I][ok]))
    return best


def value_sick(x, K, n, c):
    v = np.zeros(6 * K)
    v[:K] = 1.0 / K
    best, seen, d = 1.0, 0.0, np.diag
    S, I, R, Y, Q, H = (slice(k * K, (k + 1) * K) for k in range(6))
    for q in x:
        t = np.exp(np.clip(q[0], -5, 2.5))
        lam = np.exp(np.clip(2 * q[1:1 + K], -9, 5))
        sig = np.tanh(3 * q[1 + K:1 + 2 * K])
        w = 1 / (1 + np.exp(np.clip(-2 * q[1 + 2 * K:1 + 3 * K] - 2, -50, 50)))
        g = c * w / (1 + np.exp(np.clip(-2 * q[1 + 3 * K:1 + 4 * K] - 2, -50, 50)))
        m = np.exp(np.clip(2 * q[1 + 4 * K:1 + 4 * K + K * K], -9, 3)).reshape(K, K)
        ms = np.exp(np.clip(2 * q[1 + 4 * K + K * K:], -9, 3)).reshape(K, K)
        A = np.zeros((6 * K, 6 * K))
        for a, b, e in ((S, I, R), (Y, Q, H)):
            A[a, a], A[a, e] = -d(lam), d(w)
            A[b, a], A[b, b] = d(lam), -d(g)
            A[e, b], A[e, e] = d(g), -d(w)
        A[Y, S] -= d(lam * sig)
        A[Q, S] += d(lam * sig)
        for B, mm in ((S, m), (I, ms), (R, m), (Y, m), (Q, ms), (H, m)):
            mm = mm - d(d(mm))
            A[B, B] += mm.T - d(mm.sum(1))
        v = expm(A * t) @ v
        seen += t * lam.min()
        ok = v[I] > 1e-7
        if ok.any() and seen > 0.5:
            best = min(best, np.min((v[I][ok] - np.abs(v[Q][ok])) / v[I][ok]))
    return best


def climb(job):
    K, n, c, mode, seed, steps = job
    rng = np.random.default_rng(seed)
    dim = n * (1 + 4 * K + K * K * (2 if mode == "sick" else 1))
    top = 1.0
    for _ in range(4):
        x = rng.normal(0, 1, dim)
        f, size = value(x, K, n, c, mode), 0.5
        for _ in range(steps):
            y = x + (size * rng.normal(0, 1, dim) if rng.random() < 0.5
                     else 3 * size * rng.normal(0, 1, dim) * (rng.random(dim) < 2 / dim))
            fy = value(y, K, n, c, mode)
            if fy < f:
                x, f, size = y, fy, size * 1.3
            else:
                size = max(size * 0.97, 1e-4)
        top = min(top, f)
        if top < -1e-6:
            break
    return K, n, c, mode, seed, top


if __name__ == "__main__":
    jobs = [(K, n, c, "same", sd, 4000) for c in (2.0, 3.0, 5.0) for K, n in ((2, 4), (2, 6), (3, 4)) for sd in (1, 2, 3)]
    jobs += [(2, 4, 2.0, "sick", sd, 4000) for sd in (1, 2)]
    with Pool(4) as pool:
        for K, n, c, mode, sd, b in pool.imap(climb, jobs):
            print(f"g <= {c} w  cities {K}  periods {n}  moving: {mode:4}  seed {sd}   min (i-|j|)/i = {b:+.6f}", flush=True)

"""Test of Theorem 1: random networks, random periodic contacts and rates with g_k(t) <= 2 w_k(t).
Two far apart starts must meet; the largest |log(I^1/I^2)| over cities
must go to 0."""
from multiprocessing import Pool
import numpy as np
from numba import njit


@njit(cache=True, error_model="numpy")
def sim(X, B, G, W, h, periods):
    P, n = B.shape[0], B.shape[1]
    out = np.empty(periods)

    def f(X, k):
        Y = np.empty_like(X)
        for a in range(2):
            F = B[k] @ X[a, 0]
            for c in range(n):
                i = X[a, 0, c]; r = X[a, 1, c]
                Y[a, 0, c] = F[c] * (1 - i - r) - G[k, c] * i
                Y[a, 1, c] = G[k, c] * i - W[k, c] * r
        return Y
    for p in range(periods):
        mx = 0.
        for k in range(P):                    # rates constant on each step
            a = f(X, k); b = f(X + h / 2 * a, k); c = f(X + h / 2 * b, k); d = f(X + h * c, k)
            X = X + h / 6 * (a + 2 * b + 2 * c + d)
            mx = max(mx, np.max(np.abs(np.log(X[0, 0] / X[1, 0]))))
        out[p] = mx
    return out


def case(g, lo, hi):
    n = g.integers(1, 6); P = 600; T = np.exp(g.uniform(-1, 1.7))
    t = np.arange(P) / P
    def wave(shape, amp):
        a = np.zeros((P,) + shape)
        for k in (1, 2, 3):
            a += (g.normal(size=shape) * amp / k) * np.cos(2 * np.pi * (k * t.reshape((P,) + (1,) * len(shape)) + g.random(shape)))
        return np.exp(a)
    W = wave((n,), 0.5)
    G = W * np.exp(g.uniform(np.log(lo), np.log(hi), size=(P // 50, n))).repeat(50, 0)
    B = wave((n, n), 1.5) * np.exp(g.normal(size=(n, n)))
    B *= np.exp(g.uniform(0.1, 1.5)) * G.mean() / max(abs(np.linalg.eigvals(B.mean(0))))
    X = np.empty((2, 2, n))
    X[:, 0] = np.exp(g.uniform(-9, -.7, (2, n))); X[:, 1] = g.uniform(0, .4, (2, n))
    return X, B, G, W, T / P, int(40 / T) + 30


def multiplier(B, G, h):
    """Growth of a few cases over one period (infection-free state)."""
    n = B.shape[1]; M = np.eye(n)
    for b, g in zip(B, G):
        H = h * (b - np.diag(g))
        M = (np.eye(n) + H + H @ H / 2 + H @ H @ H / 6) @ M
    return max(abs(np.linalg.eigvals(M)))


def block(a):
    seed, N = a
    g = np.random.default_rng(seed); r = np.zeros(4, int)
    for _ in range(N):
        X, B, G, W, h, periods = case(g, .2, 2.)
        if multiplier(B, G, h) <= 1:
            r[1] += 1                          # infection dies out, not covered
            continue
        for tries in (1, 8, 64):               # slow close to the threshold
            o = sim(X, B, G, W, h, periods * tries)
            if not o[-1] > 1e-6:
                break
        r[2] += o[-1] <= 1e-6
        r[3] += not np.isfinite(o[-1])
    r[0] = N
    return r


def control(seed):
    """One city, g/w = 40, eps = 0.3: a 2 T rhythm is known there (cosine.py), so two random
    starts should end in opposite phases about half the time."""
    g = np.random.default_rng(seed); P = 600; T = 2.13; c = 40.
    B = (1.15 * c * (1 + .3 * np.cos(2 * np.pi * (np.arange(P) + .5) / P))).reshape(P, 1, 1)
    X = np.empty((2, 2, 1))
    X[:, 0] = np.exp(g.uniform(-9, -.7, (2, 1))); X[:, 1] = g.uniform(0, .4, (2, 1))
    return sim(X, B, np.full((P, 1), c), np.ones((P, 1)), T / P, 100)[-1] > 1e-3


if __name__ == "__main__":
    with Pool(4) as p:
        r = np.sum(p.map(block, [(sd, 50) for sd in range(4)]), axis=0)
        print(f"g_k(t)/w_k(t) in 0.2..2: {r[0]} cases, {r[1]} without persistent infection, "
              f"{r[2]} of the other {r[0] - r[1]} meet, numerical breakdown {r[3]}", flush=True)
        print(f"control g/w = 40, one city: {sum(p.map(control, range(40)))} of 40 pairs of starts do not meet")

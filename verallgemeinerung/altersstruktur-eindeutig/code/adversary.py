"""Adversarial float search against the key lemma |j| <= i (BEWEIS.md, section 2).

Time is rescaled so that w = 1; g_k in [0, c] may change after every pulse.  The force of
infection is a train of pulses z_k with signs sigma_k in [-1, 1] and waiting times t_k; between
pulses the linear flow is exact.  A hill climb minimises (i - j)/i.  Expected: >= 0 for c <= 2,
negative values for c > 2.  Hint only, not a proof.
"""
import numpy as np
from multiprocessing import Pool
from numba import njit


@njit(cache=True, error_model="numpy")
def gap(x, c):
    n = len(x) // 4
    s, i, r, p, D = 1.0, 0.0, 0.0, 0.0, 0.0
    best = 1e6
    for k in range(n):
        z = np.exp(min(max(x[k], -5.0), 3.0))
        t = np.exp(min(max(x[n + k], -5.0), 2.3))
        g = c / (1 + np.exp(-x[2 * n + k]))
        sig = np.tanh(3 * x[3 * n + k])
        e, m = np.exp(-z), -np.expm1(-z)
        D += (1 - sig) * s * m + p * m + sig * s * (m - z * e)
        p = p * e + sig * s * z * e
        i, s = i + s * m, s * e
        # only judge gaps that are not a trivial consequence of a tiny first pulse
        if k > 0 and i > 1e-9:
            best = min(best, D / i)
        eg, ew = np.exp(-g * t), np.exp(-t)
        q = g * (ew - eg) / (g - 1) if abs(g - 1) > 1e-7 else g * t * eg
        j = i - D
        rho = p - j
        r, i = i * q + r * ew, i * eg
        s = 1 - i - r
        rho = j * q + rho * ew
        D *= eg
        p = rho + i - D
    return best


@njit(cache=True)
def climb(c, n, seed, starts, steps):
    np.random.seed(seed)
    B = 1e9
    for _ in range(starts):
        x = np.random.normal(0, 1.2, 4 * n)
        f, size = gap(x, c), 0.8
        for _ in range(steps):
            y = x.copy()
            if np.random.random() < 0.5:
                y += size * np.random.normal(0, 1, 4 * n)
            else:
                y[np.random.randint(4 * n)] += 3 * size * np.random.normal()
            fy = gap(y, c)
            if fy < f:
                x, f, size = y, fy, size * 1.3
            else:
                size = max(size * 0.97, 1e-5)
        B = min(B, f)
    return B


def job(a):
    c, n, seed = a
    return c, n, seed, climb(c, n, seed, 60, 15000)


if __name__ == "__main__":
    climb(2.0, 2, 1, 1, 2)
    jobs = [(c, n, sd) for c in (1.0, 2.0, 2.2, 2.5, 4.0, 10.0) for n in (3, 5, 8) for sd in (1, 2)]
    with Pool(4) as P:
        for c, n, sd, b in P.imap(job, jobs):
            print(f"g <= {c:4} w   pulses {n}  seed {sd}   min (i-j)/i = {b:+.6f}", flush=True)

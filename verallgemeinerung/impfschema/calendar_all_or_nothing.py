"""Booster dates that infection does not move (exact calendar, period 1), ALL-OR-NOTHING protection with survival curve P.
Limit kernel k(c) = D(c) int_0^{1-c} s, D + F P*D = P (difference in the chance of being susceptible c later between a
susceptible and a freshly protected person), s = share susceptible at time a after the date (SATZ.md, section 5).
Random search with local ascent for zeros of khat in Re z >= 0. P: mixture of up to three Gamma laws (cv >= 0.05) and a
share that is never protected; force of infection F between 0.003 and 30 per period."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from multiprocessing import Pool
from scipy.linalg import solve_triangular, toeplitz
from calendar_kernel import lead, surv


def curve(p, x):
    hg = np.exp(np.append(p[3:6], 0)); hg /= hg.sum(); cv = np.clip(np.exp(p[6:9]), .05, 1.5)
    P = sum(q * surv(x, m, c) for m, q, c in zip(np.exp(p[:3]), hg, cv))
    if p[9] > 0:                                  # share hg[3] gets no protection
        return P, np.exp(np.clip(p[10], -6, 3.4))
    return P / (1 - hg[3]), np.exp(np.clip(p[10], -6, 3.4))


def kernel(P, F):
    """trapezoid rule on c = 0, h, .., 1"""
    n = len(P) - 1; h = 1 / n
    A = np.tril(toeplitz(P, np.zeros(n + 1))) * F * h
    A[:, 0] *= .5
    A[np.arange(n + 1), np.arange(n + 1)] = np.append(0, np.full(n, F * h * P[0] / 2))
    D = solve_triangular(np.eye(n + 1) + A, P, lower=True)
    # s: share susceptible after the date: 1 - s = P + F P*s  ->  s + F P*s = 1 - P
    A[np.arange(n + 1), 0] = F * h * P / 2; A[0, 0] = 0
    s = solve_triangular(np.eye(n + 1) + A, 1 - P, lower=True)
    S = np.append(0, np.cumsum((s[1:] + s[:-1]) / 2) * h)[::-1]
    return D * S


def value(p, n=500):
    P, F = curve(p, np.arange(n + 1) / n)
    k = kernel(P, F)
    return lead(k) if k[0] > 1e-9 else (-9., 0.)


def attack(seed):
    r = np.random.default_rng(seed)
    st = lambda: np.concatenate([r.uniform(-2.5, .5, 3), r.normal(0, 1.5, 3), r.uniform(-3, 0, 3), [r.choice([-1, 1])], [r.uniform(-5, 3.4)]])
    x = max((st() for _ in range(10)), key=lambda p: value(p)[0]); b = value(x); size = .5
    for _ in range(110):
        y = x + (r.random(11) < .4) * r.normal(0, size, 11); y[9] = x[9]; y[:3] = np.clip(y[:3], -4, 1.5)
        q = value(y)
        if q[0] > b[0]:
            x, b = y, q; size = min(1, size * 1.3)
        else:
            size = max(.03, size * .95)
    return b, value(x, 2000), x


if __name__ == "__main__":
    print(__doc__)
    with Pool(4) as p:
        R = sorted(p.map(attack, range(48), chunksize=1), key=lambda r: -r[1][0])
    print("runs 48, about 5800 cases; best cases with Re z > 0 on the grid n = 2000: %d" % sum(r[1][0] > 0 for r in R))
    for b, f, x in R[:8]:
        P, F = curve(x, np.linspace(0, 1, 9))
        print("  n=500 %.4f %.2f  n=2000 %.4f %.2f | F = %.3g, P at 9 points %s" % (*b, *f, F, np.round(P, 2)))

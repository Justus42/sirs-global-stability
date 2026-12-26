"""Reviewer's search for pull request 348, section 4: one-peak densities of zeta WITH a long tail, one sharp pulse per period 1.

Density constant on cells: width 1/N up to 4 periods, then blocks growing by 30 percent up to L periods.
omega*E sin(omega zeta) = sum d_j (cos(omega a_j) - cos(omega b_j)) is 2 pi N periodic and even, so omega in (0, pi N] suffices.
Constraint imposed by cutting planes on a grid of spacing 0.4/L.  Psi is concave in P: every linear programme descends.
Floating point: a hint.   usage: one_peak_tail.py N L slack
"""
import os
os.environ['OMP_NUM_THREADS'] = '1'
import sys
from multiprocessing import Pool

import numpy as np
from scipy.optimize import linprog

N, L, slack = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
e = list(range(4 * N + 1))
while e[-1] < L * N:
    e.append(min(L * N, e[-1] + max(N, int(.3 * e[-1]) // N * N)))
e = np.array(e) / N
wid = np.diff(e)
K = len(wid)
om = np.linspace(0, np.pi * N, int(np.pi * N * L / .4))[1:]
om = np.unique(np.r_[om, np.geomspace(.01 / L, 1, 200)])
B = np.zeros((N + 1, K))                      # F at grid points from cell masses
for j in range(K):
    if wid[j] < 1:
        B[:, j] = np.arange(N + 1) > (j % N)
    else:
        B[:, j] = np.arange(N + 1) / N


def rows(o):                                  # E sin(o zeta)/min(1, ...) per unit mass
    return (np.cos(np.outer(o, e[:-1])) - np.cos(np.outer(o, e[1:]))) / o[:, None] / wid


def lnm(a, b):
    d = b - a
    sm = np.abs(d) < 1e-5 * (a + b)
    d_ = np.where(sm, 1, d)
    v = np.where(sm, np.log((a + b) / 2), (b * np.log(b) - a * np.log(a)) / d_ - 1)
    return v, np.where(sm, .5 / a, (v - np.log(a)) / d_), np.where(sm, .5 / b, (np.log(b) - v) / d_)


def job(a):
    s, m = a
    D = np.zeros((K - 1, K))
    for j in range(K - 1):
        D[j, j], D[j, j + 1] = -1 / wid[j], 1 / wid[j + 1]
    D[:m] *= -1
    act = om[::max(1, len(om) // 300)]
    A = np.vstack([-rows(act), D])
    b = np.r_[np.full(len(act), slack), np.zeros(K - 1)]
    best, info = 9., None
    for start in range(3):
        rng = np.random.default_rng(start)
        g = rng.normal(size=K) if start else ((e[:-1] + wid / 2) % 1 - .5) ** 2
        last = 9.
        for it in range(30):
            while True:                       # cutting planes
                r = linprog(g / np.abs(g).max(), A_ub=A, b_ub=b, A_eq=np.ones((1, K)), b_eq=[1.], method='highs')
                if r.x is None:
                    return best, a, info
                val = np.concatenate([rows(c) @ r.x for c in np.array_split(om, max(1, len(om) // 20000))])
                bad = np.where(val < -slack - 1e-7)[0]
                if len(bad) == 0:
                    break
                bad = bad[np.argsort(val[bad])[:60]]
                A = np.vstack([A, -rows(om[bad])])
                b = np.r_[b, np.full(len(bad), slack)]
            S = s + B @ r.x
            v, va, vb = lnm(S[:-1], S[1:])
            mS = ((S[:-1] + S[1:]) / 2).mean()
            q = np.log(mS) - v.mean()
            psi = v.mean() + np.log(np.log1p(1 / s))
            if psi / q > last - 1e-7:
                break
            last = psi / q
            if last < best:
                best, info = last, (psi, r.x[e[:-1] >= 4].sum(), r.x @ (e[:-1] + wid / 2), np.abs(S - s - np.arange(N + 1) / N).max())
            w = np.ones(N + 1) / N
            w[[0, -1]] /= 2
            d = np.zeros(N + 1)
            d[:-1] += va / N
            d[1:] += vb / N
            g = (d / q - psi / q ** 2 * (w / mS - d)) @ B
            g = g - g.mean()
    return best, a, info


if __name__ == '__main__':
    peaks = [max(1, round(N * x)) for x in (.15, .3, .4, .5, .6, .8, 1.5, 2.5)]
    with Pool(4) as pool:
        R = [r for r in pool.map(job, [(s, m) for s in (.03, .3, 1, 3) for m in peaks], chunksize=1) if r[2]]
    r = min(R, key=lambda r: r[0])
    print("N=%d zeta<=%d periods slack=%g: smallest ratio %.4f (Psi %.4f) at s=%g, peak %.2f; mass beyond 4 periods %.3f, E zeta %.2f, max |F(x)-x| %.3f"
          % (N, L, slack, r[0], r[2][0], r[1][0], r[1][1] / N, r[2][1], r[2][2], r[2][3]), flush=True)

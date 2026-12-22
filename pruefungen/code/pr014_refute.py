"""Attempt to refute Satz 1 and Satz 2 of pull request 14 by simulation. A hint, never a proof.

Written for the review, independent of the programs in the pull request. Needs numpy and scipy.
For random networks that meet the hypotheses (often exactly d = g, or 0.1 % above the limit of
condition S; often a one-way ring) and hostile starts it checks

  * the end point is the endemic equilibrium (relative distance V < 1e-6),
  * V = max(|p|, |q|/b, |p-q|/m) never grows between output times (by more than 1e-7 (1 + V)),
  * the equilibrium is linearly stable (largest real part of the Jacobian < 0).

Positive controls, same code: (1) immunity in K = 30 stages with d = 0.1 g, known to oscillate;
(2) a reducible W, where a second endemic equilibrium attracts some starts.
"""
import sys
from multiprocessing import Pool

import numpy as np
from scipy.integrate import solve_ivp


def rhs(W, g, d, K):
    n = len(g)

    def f(_, u):
        y, z = u[:n], u[n:].reshape(K, n)
        out = np.empty((K + 1, n))
        out[0] = (1 - y - z.sum(0)) * (W @ y) - g * y
        inflow = g * y
        for k in range(K):  # every stage is left at rate K d: mean duration 1/d
            out[k + 1] = inflow - K * d * z[k]
            inflow = K * d * z[k]
        return out.ravel()
    return f


def jac(W, g, d, K):
    n = len(g)
    base = np.zeros(((K + 1) * n,) * 2)
    i = np.arange(n)
    for k in range(K):
        base[(k + 1) * n + i, k * n + i] = g if k == 0 else K * d
        base[(k + 1) * n + i, (k + 1) * n + i] = -K * d

    def J(_, u):
        A = base.copy()
        y, z = u[:n], u[n:].reshape(K, n)
        w = W @ y
        A[:n, :n] = (1 - y - z.sum(0))[:, None] * W
        A[i, i] -= g + w
        for k in range(K):
            A[i, (k + 1) * n + i] = -w
        return A
    return J


def equilibrium(W, g, d):
    """Newton on y -> x W y - g y with x = 1 - (1 + g/d) y, started from above."""
    r = 1 + g / d
    y = 1 / r
    for _ in range(20000):  # decreases to the largest fixed point
        old, y = y, (W @ y) / (g + r * (W @ y))
        if np.max(1 - y / old) < 1e-7:
            break
    for _ in range(60):
        w = W @ y
        step = np.linalg.solve(np.diag(1 - r * y) @ W - np.diag(r * w + g), (1 - r * y) * w - g * y)
        y = y - step
        if np.max(np.abs(step / y)) < 1e-14:
            break
    return y


def limit(g, w):
    lo, hi = np.zeros_like(g), g.copy()
    for _ in range(60):
        mid = (lo + hi) / 2
        ok = (g**2 - mid**2) * (w + mid) < 2 * g * mid**2
        lo, hi = np.where(ok, lo, mid), np.where(ok, mid, hi)
    return hi


def shape(g, d, w):
    e = 0.3 * np.minimum(1, d / g)
    for _ in range(60):
        b, m = 1 + e, 1 + d / g - e
        ok = g * (b + 1 - m) + w * np.maximum((1 + g / d) * b - m, 0) < d * m
        if ok.all():
            break
        e = np.where(ok, e, e / 2)
    return b, m


def network(rng, mode):
    n = int(rng.integers(1, 9)) if rng.random() < .95 else 25
    W = np.zeros((n, n))
    if rng.random() < .5:
        W = rng.lognormal(0, 1.5, (n, n)) * (rng.random((n, n)) < rng.uniform(0, .6))
    for i in range(n):
        W[i, (i + 1) % n] += rng.lognormal(0, 1)
    g = rng.lognormal(0, 1, n)
    W *= (1 + 10 ** rng.uniform(-1.3, 1.3)) / max(abs(np.linalg.eigvals(W / g[:, None])))
    w = W.sum(1)
    if mode == "d=g":
        d = g.copy()
    elif mode == "d>=g":
        d = g * np.where(rng.random(n) < .5, 1, 1 + 10 ** rng.uniform(-3, 1.5, n))
    elif mode == "S":
        d = 1.001 * limit(g, w)
    else:
        d = 0.1 * g
    return W, g, d


def start(rng, n):
    kind = int(rng.integers(6))
    y, z = rng.dirichlet([.5] * 3, n)[:, :2].T.copy()
    if kind == 1:                       # almost no infection anywhere
        y, z = y * 1e-12, z * 1e-3
    if kind == 2:                       # one infected city, all others completely immune
        y[:], z[:] = 0, 1
        y[0], z[0] = .01, .5
    if kind == 3:                       # one city, tiny infection, the rest susceptible
        y[:], z[:] = 0, 0
        y[rng.integers(n)] = 1e-9
    if kind == 4:                       # everybody infected
        y[:], z[:] = 1, 0
    if kind == 5:                       # some cities free of infection, tiny elsewhere
        y *= 10 ** rng.uniform(-12, 0, n) * (rng.random(n) < .5)
        y[0] = max(y[0], 1e-12)
    return kind, y, z


def one(W, g, d, K, y0, z0, ye):
    """Largest V growth and final V."""
    n = len(g)
    ze = g / d * ye
    b, m = shape(g, d, W.sum(1)) if K == 1 else (np.ones(n), np.ones(n))
    e = np.concatenate([ye, np.tile(ze / K, K)])
    J = jac(W, g, d, K)
    s = np.linalg.eigvals(J(0, e)).real.max()
    grow = np.linalg.eigvals(W - np.diag(g)).real.max()
    T = 90 / grow + 40 / abs(s) + 20 / d.min() if K == 1 else 300 / g.min()
    t = np.concatenate([[0], np.geomspace(1e-4 / g.max(), T, 150)])
    sol = solve_ivp(rhs(W, g, d, K), (0, T), np.concatenate([y0, np.tile(z0 / K, K)]), method="LSODA",
                    jac=J, t_eval=t, rtol=1e-9, atol=1e-18)
    if not sol.success:
        return s, np.nan, np.nan
    y = sol.y[:n].T
    z = sol.y[n:].T.reshape(-1, K, n).sum(1)
    p, q = y / ye - 1, z / ze - 1
    V = np.maximum(np.maximum(abs(p), abs(q) / b), abs(p - q) / m).max(1)
    return s, np.max(np.diff(V) / (1 + V[:-1])), V[-1]


def job(a):
    seed, mode, N = a
    rng = np.random.default_rng(seed)
    K = 30 if mode == "CONTROL stages" else 1
    out = dict(runs=0, failed=0, far=0, grows=0, unstable=0, smax=-np.inf, wmax=0., gmax=-np.inf)
    kinds = [0] * 6
    for _ in range(N):
        W, g, d = network(rng, mode)
        if mode == "CONTROL stages":
            n = min(len(g), 3)          # equal cities in a one-way ring, R0 = 3
            W, g = 3 * np.roll(np.eye(n), 1, axis=1), np.ones(n)
            d = .1 * g
        if mode == "CONTROL reducible":
            W, g, d = np.array([[3., 0], [1, 3]]), np.ones(2), np.ones(2)
        ye = equilibrium(W, g, d)
        res = np.abs((1 - (1 + g / d) * ye) * (W @ ye) / (g * ye) - 1).max()
        assert (ye > 0).all() and res < 1e-8, (mode, W, g, d, ye, res)
        for _ in range(2):
            kind, y0, z0 = start(rng, len(g))
            if mode == "CONTROL reducible" and rng.random() < .5:
                y0[0] = 0
                y0[1] = max(y0[1], .01)
                z0[1] = min(z0[1], .5)
            s, growth, end = one(W, g, d, K, y0, z0, ye)
            kinds[kind] += 1
            out["runs"] += 1
            out["failed"] += bool(np.isnan(end))
            out["far"] += bool(end > 1e-6)
            out["grows"] += bool(growth > 1e-7)
            out["unstable"] += bool(s >= 0)
            out["smax"] = max(out["smax"], s / g.min())
            out["wmax"], out["gmax"] = np.fmax(out["wmax"], end), np.fmax(out["gmax"], growth)
    return mode, out, kinds


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    jobs = [(100 * k + i, mode, N) for k, mode in enumerate(["d=g", "d>=g", "S"]) for i in range(4)]
    jobs = [(900, "CONTROL stages", 5), (901, "CONTROL reducible", 40)] + jobs
    total = {}
    with Pool(4) as pool:
        for mode, o, kinds in pool.imap(job, jobs):
            t = total.setdefault(mode, (dict.fromkeys(o, 0) | dict(smax=-np.inf, gmax=-np.inf), [0] * 6))
            for k in o:
                t[0][k] = max(t[0][k], o[k]) if k.endswith("max") else t[0][k] + o[k]
            t[1][:] = [a + b for a, b in zip(t[1], kinds)]
    for mode, (o, kinds) in total.items():
        print(f"{mode:18} runs {o['runs']:5}  solver failed {o['failed']}  not at e* {o['far']:4}  "
              f"V grows {o['grows']:4}  unstable e* {o['unstable']:3}  worst end {o['wmax']:.1e}  "
              f"worst growth {o['gmax']:.1e}  max Re/g_min {o['smax']:.1e}  starts by kind {kinds}")

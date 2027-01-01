"""Reviewer check of pull request 429 (floating point): Theorem 2 itself. A town is driven by an ARBITRARY periodic
force F(t) (not F = lambda*J), the periodic solution is found from the linear system, and <ln S> - ln(<J>/<F>) is computed.
Control: one more fully protected stage and small sigma; there the inequality must fail somewhere."""
import numpy as np
rng = np.random.default_rng(1); n = 600
def excess(F, h, rates, s):
    """stages: len(rates)-1 full ones, then the partial one, then susceptible; implicit midpoint, exact linear period map"""
    K = len(rates) + 1; A = np.zeros((K, K))
    for i, r in enumerate(rates): A[i, i] -= r; A[i + 1, i] += r
    g = np.zeros(K); g[-2], g[-1] = s, 1.; B = -np.diag(g); B[0] += g; I = np.eye(K); P = I; steps = []
    for f in F:
        Q = A + f * B; E = np.linalg.solve(I - h / 2 * Q, I + h / 2 * Q); steps.append(E); P = E @ P
    v = np.linalg.lstsq(np.vstack([P - I, np.ones(K)]), np.r_[np.zeros(K), 1.], rcond=None)[0]; S = []
    for E in steps: nv = E @ v; S.append(g @ (v + nv) / 2); v = nv
    S = np.array(S); return np.log(S).mean() - np.log((S * F).mean() / F.mean()), S.min()
def force():
    t = np.arange(n) / n; kind = rng.integers(3)
    if kind == 0: f = np.exp(rng.uniform(0, 4) * np.cos(2 * np.pi * t))
    elif kind == 1: f = np.where(t < rng.uniform(.02, .9), 1., 10 ** rng.uniform(-4, 0))
    else: f = np.exp(sum(rng.normal(0, 1.5 / j) * np.cos(2 * np.pi * (j * t + rng.random())) for j in range(1, 6)))
    return f / f.mean() * 10 ** rng.uniform(-1.5, 1.5)
def series(name, runs, rates, sig):
    out = []
    for _ in range(runs):
        T = 10 ** rng.uniform(-.5, 2); e, lo = excess(force(), T / n, rates(), sig())
        if lo > 0: out.append(e)
    out = np.array(out); print(f"{name:34s} {len(out)} forces, smallest excess {out.min():.2e}, negative beyond 1e-7: {(out < -1e-7).sum()}")
series('two steps (theorem)', 3000, lambda: [10 ** rng.uniform(-1.5, 1.5), 1.], lambda: rng.random())
series('control: three stages, sigma<0.02', 1500, lambda: [10 ** rng.uniform(-.3, .3), 10 ** rng.uniform(-.3, .3), 1.], lambda: .02 * rng.random())

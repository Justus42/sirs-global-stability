"""Theorem 2 of pull request 217: numerical attack on both bounds, on (A) and on (b), plus the table. Floating point.

beta is prescribed (not y*), the equilibrium is computed by a damped Newton iteration with checks.
Cities differ in beta up to a factor 100, stays differ up to a factor 1000, movement patterns include one-way rings,
stars and nearly disconnected networks. Many draws sit exactly on the limit of the hypothesis.
"""
import sys, numpy as np
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

def equilibrium(P, beta, d):
    n = beta.shape[1]; I = np.eye(n); K = np.linalg.inv(d[:, None, None]*I - P)
    y = np.maximum(1 - 1/beta, 1e-3)*(d/(1 + d))[:, None]
    A = np.einsum('bij->bij', K)
    for _ in range(80):
        x = 1 - y - np.einsum('bij,bj->bi', K, y)
        r = beta*x*y - y + np.einsum('bij,bj->bi', P, y)
        J = P - I + (beta*x)[:, :, None]*I - (beta*y)[:, :, None]*(I + K)
        s = np.linalg.solve(J, r[:, :, None])[:, :, 0]
        t = np.minimum(1, 0.7/np.max(np.maximum(s/y, 1e-9), axis=1))[:, None]
        y = y - t*s
    z = np.einsum('bij,bj->bi', K, y); x = 1 - y - z
    r = beta*x*y - y + np.einsum('bij,bj->bi', P, y)
    ok = (np.abs(r).max(1) < 1e-13) & (y.min(1) > 0) & (x.min(1) > 0)
    return x, y, z, ok

tot = 0; worst = dict(A=9e9, b=9e9, low=9e9, up=9e9, x=9e9); lost = 0
for rep in range(240):
    n = rng.integers(2, 8); B = 4000; I = np.eye(n)
    d = np.exp(rng.uniform(np.log(1e-5), np.log(1/20), B)); d[:B//4] = 1/20
    mu = np.exp(rng.uniform(np.log(1e-4), 0, B)); mu[:B//8] = 1
    q = 1.1*mu; lim = 1 + mu + (q + np.sqrt(q*q + 4*q*(1 + 2*mu)))/2      # (r-1-mu)^2 = 1.1 mu (r+mu)
    rho = lim*np.where(rng.random(B) < .6, 1 + 1e-12, np.exp(rng.exponential(.3, B)))
    m = mu*d; beta = (rho*(1 + m))[:, None]*np.exp(rng.uniform(0, np.log(100), (B, n))*(rng.random((B, n)) < rng.random((B, 1))))
    beta[np.arange(B), rng.integers(0, n, B)] = rho*(1 + m)
    kind = rng.integers(0, 4); C = np.exp(rng.normal(0, 3, (B, n, n)))
    if kind == 1: C = C*np.roll(I, 1, axis=1) + 1e-9
    if kind == 2: C = C*((np.arange(n) == 0)[:, None] | (np.arange(n) == 0)[None, :]) + 1e-9
    C = C*(1 - I); C = C/C.sum(2, keepdims=True)
    f = np.exp(rng.uniform(np.log(1e-3), 0, (B, n))*(rng.random((B, 1)) < .5)); f[np.arange(B), rng.integers(0, n, B)] = 1
    out = m[:, None]*f; P = C*out[:, :, None] - out[:, :, None]*I
    x, y, z, ok = equilibrium(P, beta, d); lost += (~ok).sum()
    M = beta[:, :, None]*x[:, :, None]*I - I + P
    w = np.linalg.svd(np.swapaxes(M, 1, 2))[2][:, -1, :]; c = np.abs(w); ok &= (np.abs(w).min(1) > 1e-13)
    ckP = np.einsum('bi,bij->bj', c*z, P)
    A = beta*(1 - z); b = (1 + d)[:, None] - ckP/(c*z)
    low = d*(rho - 1 - mu)/(rho*(1 + d + m)); up = d*(1 + mu/rho)/(1 + d)
    tot += ok.sum()
    for k, v in dict(A=A.min(1), b=b.min(1), low=y.min(1)/low, up=up/y.max(1), x=1/(rho*x.max(1))).items():
        worst[k] = min(worst[k], v[ok].min())
print(f'{tot} networks inside the hypotheses ({lost} without converged equilibrium dropped); smallest value of')
print(f'  beta(1-z*)/gamma = {worst["A"]:.6f} (A needs >= 1); slack in (b) = {worst["b"]:.4f} (needs >= 0)')
print(f'  y*/lower bound = {worst["low"]:.6f}; upper bound/max y* = {worst["up"]:.6f}; 1/(rho x*) = {worst["x"]:.6f} (all need >= 1)')
if len(sys.argv) < 3:
    for r in (1.2, 1.5, 2, 3, 4, 4.45):
        a, b_ = 0.0, 1.0
        if (r - 2)**2 >= 1.1*(r + 1) and r > 2: a = 1.0
        else:
            for _ in range(60):
                t = (a + b_)/2; a, b_ = (t, b_) if r > 1 + t and (r - 1 - t)**2 >= 1.1*t*(r + t) else (a, t)
        print(f'  table: rho {r}: mu up to {a:.4f}, stay at least {1/a:.2f} immunity durations')

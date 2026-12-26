"""Do networks settle for spiky infectiousness?  Renewal equations with random networks of 3 cities.

Each city has its own law of zeta (SIRS with random rates, or gamma of shape 1..2), infectiousness is a
narrow window at a random age (admissible, since P > 0 there), and
the start is an arbitrary random infection history, i.e. also people already recovered and still immune.
Control: same means, but gamma laws of shape 20.  Floating point, first order scheme, a hint and no proof.
"""
import sys

import numpy as np
from scipy.special import gammaincc

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
B, N, dt, L, END = 60, 3, 0.05, 70.0, 900.0
K = int(L / dt)
a = dt * np.arange(1, K + 1)

same = np.arange(B) < B // 2                          # in half of the networks all cities are alike
alike = lambda q: np.where(same[:, None], q[:, :1], q)
kind = alike(rng.random((B, N)) < 0.6)
T = alike(rng.uniform(3, 6, (B, N)))                       # mean of zeta
v = alike(rng.uniform(0.02, 0.499, (B, N)))                # share of the shorter SIRS stage
c, d = 1 / (v * T), 1 / ((1 - v) * T)
k = alike(rng.uniform(1, 2, (B, N)))
P = np.where(kind[..., None],
             (d[..., None] * np.exp(-c[..., None] * a) - c[..., None] * np.exp(-d[..., None] * a)) / (d - c)[..., None],
             gammaincc(k[..., None], k[..., None] * a / T[..., None]))
Pc = gammaincc(20, 20 * a / T[..., None])

# infectiousness: city j infects during a window [s, s+w] after infection, weights R_ij
s = T * 10 ** alike(rng.uniform(-2, -0.3, (B, N)))
w = T * 10 ** alike(rng.uniform(-2, -0.5, (B, N)))
win = ((a >= s[..., None]) & (a <= (s + w)[..., None] + dt)).astype(float)
win /= win.sum(-1, keepdims=True)
R = 10 ** rng.uniform(-2, 0, (B, N, N))
R *= (10 ** rng.uniform(0.1, 1.0, B) / np.abs(np.linalg.eigvals(R)).max(-1))[:, None, None]

past = np.exp(3 * np.sin(rng.uniform(0.3, 3, (B, N, 1)) * a + rng.uniform(0, 6.3, (B, N, 1))))


def run(P):
    J = past * (0.9 / (dt * (past * P).sum(-1)).max(-1))[:, None, None]
    H = np.concatenate([J[..., ::-1], np.zeros((B, N, int(END / dt)))], -1)
    P0, w0 = P[..., ::-1], win[..., ::-1]
    F = np.empty((B, N, int(END / dt)))
    for n in range(F.shape[-1]):
        h = H[..., n:n + K]
        f = np.einsum("bij,bj->bi", R, np.einsum("bjk,bjk->bj", w0, h))
        S = np.maximum(1 - dt * np.einsum("bjk,bjk->bj", P0, h), 0) / (1 + dt * f)
        H[..., n + K] = S * f
        F[..., n] = f
    q = int(150 / dt)
    amp = lambda x: np.log(x + 1e-300).std(-1).max(-1)
    print("   smallest F at the end", f"{F[..., -1].min():.2e}")
    return amp(F[..., 2 * q:3 * q]), amp(F[..., -q:])


for name, Q in (("condition (C)", P), ("control, shape 20", Pc)):
    mid, end = run(Q)
    alive = (end > 1e-3) & (end > 0.5 * mid)
    print(f"{name:18s} networks {B}  still oscillating at the end {alive.sum():3d}   "
          f"amplitude above 1e-3 but clearly falling {((end > 1e-3) & ~alive).sum():3d}   largest end amplitude {end.max():.2e}")

"""Section 7c, step 1, by brute force: spectrum of the fast part of the full ring (S and P fixed) at random and at wave states.
usage: schnell.py"""
import numpy as np
from grenz import net
rng = np.random.default_rng(3); worst = -9; bad = 0
for _ in range(300):
    b = 10**rng.uniform(-4, -.3); K = 1e9; R = net(b, K); n = 5; R.n = n
    phi = np.exp(rng.normal(0, 1.5, n)); a, y, z, N, *_ = R.frac(phi); q = np.exp(rng.normal(0, 1, n)); x = q*R.S/N; e = x*a/R.a; P = np.roll(phi, -1)/e
    u = np.concatenate([q, e, x*y/R.y, x*z/R.z, P, np.roll(phi, -1)]); J = R.jac(0, u).toarray(); f = np.r_[n:4*n, 5*n:6*n]
    ev = np.linalg.eigvals(J[np.ix_(f, f)]/K); worst = max(worst, ev.real.max()); bad += (ev.real >= 0).any()
print('300 random fast systems (5 pairs): with an eigenvalue Re >= 0:', int(bad), ' largest real part / K: %.3g' % worst)

"""Targeted search for violations of (*) far outside Theorem 1: a rare class with very long protection, the rest susceptible again
almost at once, very large force of infection. The coarse search grid does not resolve the fast classes, so the lowest values are
recomputed: F from the search is kept (piecewise constant on a fine grid), the periodic solution of the differential equations
y' = SF - y, z_k' = w_k y - g_k z_k, S = 1 - y - sum z_k is computed with matrix exponentials. Floating point, hint only.
Usage: focus.py STARTS"""
import sys, numpy as np, mixsearch as M
from multiprocessing import Pool
from scipy.linalg import expm
def params(r):
    w1 = np.exp(r.uniform(np.log(.03), np.log(.6))); g1 = np.exp(r.uniform(np.log(3e-4), np.log(3e-2))); g2 = np.exp(r.uniform(np.log(3), np.log(1e3)))
    return np.array([w1, 1 - w1]), np.array([g1, g2])
def fam(r, kind):
    w, g = params(r); f = lambda z: sum(a / (1 + z / b) for a, b in zip(w, g)) / (1 + z)
    return (lambda z: (1 - f(z)) / z), 'w=%s g=%s' % (np.round(w, 3), np.array2string(g, precision=3))
M.fam = fam
def recheck(row, FM, N):
    _, _, L, _, _, _, _, seed, p = row; w, g = params(np.random.default_rng(seed)); K = (len(p) - 1) // 2; k = np.arange(1, K + 1); x = (np.arange(N) + .5) / N
    F = np.exp(np.log(FM) - np.logaddexp(0, np.log(FM) - (p[0] + np.cos(2 * np.pi * np.outer(x, k)) @ p[1:1 + K] + np.sin(2 * np.pi * np.outer(x, k)) @ p[1 + K:])))
    A = np.zeros((N, 4, 4)); A[:, 0, :3] = -F[:, None]; A[:, 0, 3] = F; A[:, 0, 0] -= 1
    for i in (0, 1): A[:, 1 + i, 0] = w[i]; A[:, 1 + i, 1 + i] = -g[i]
    E = expm(A * L / N); P = np.eye(4)
    for m in E: P = m @ P
    e, V = np.linalg.eig(P); v = np.real(V[:, np.argmin(abs(e - 1))]); X = [v / v[3]]
    for m in E: X.append(m @ X[-1])
    X = np.array(X); S = 1 - X[:, :3].sum(1); lS = np.log(S); mean = lambda h: np.mean((h[1:] + h[:-1]) / 2)
    return (np.log(F.mean()) + mean(lS) - np.log(mean(X[:, 0]))) / (np.log(mean(S)) - mean(lS) + 1e-7), F.mean() / mean(X[:, 0])
if __name__ == '__main__':
    n = int(sys.argv[1]); low = np.inf
    for FM in (100, 1e3, 1e4):
        with Pool() as pool: R = pool.map(M.solve, [('mix', s, 120, FM) for s in range(n)], chunksize=4)
        q = sorted([r for r in R if r[5] - r[4] > 1e-2 * r[5] and r[1] < 9], key=lambda r: r[1])
        print('F <= %g: %d of %d runs with S varying by more than 1 percent, negative on the coarse grid: %d' % (FM, len(q), n, sum(r[1] < -1e-6 for r in R)))
        for r in q[:8]:
            c, (f, R0) = recheck(r, FM, 3000), recheck(r, FM, 12000); low = min(low, f)
            print('   coarse %+.4f, recomputed %+.4f / %+.4f (3000 / 12000 steps), R0=%.3g period=%.3g T=%.3g ' % (r[1], c[0], f, R0, r[2], r[3]), r[6], flush=True)
    print('smallest recomputed value: %+.4f' % low)

"""Numerical check for the reader's report on SIRS/PartialProtectionNetwork/Statement.lean. Floating point, hint only. Needs numpy."""
import numpy as np

rs = np.random.default_rng(5)


def equilibrium(c, d, s, K):
    """Fixed point of F -> K h(F) with h the number of infections at rest; also from a second start, for uniqueness."""
    h = lambda F: 1 / ((d + F) / (F * (d + s * F)) + 1 / c)
    out = []
    for F in (np.full(len(c), 1e-3), np.full(len(c), 1e3)):
        for _ in range(200000):
            G = K @ h(F)
            if abs(G / F - 1).max() < 1e-13: break
            F = G
        out.append(F)
    J = h(out[0]); z = J / c; p = c * z / (d + s * out[0])
    return p, z, out[0], abs(out[1] / out[0] - 1).max()


def run(tmax, runs, h=.025):
    res = []
    while len(res) < runs:
        n = rs.integers(2, 5)
        c, d, s = 10 ** rs.uniform(-.3, .3, n), 10 ** rs.uniform(-1, .7, n), rs.uniform(.03, .97, n)
        K = 10 ** rs.uniform(-2, .6, (n, n)) * (rs.random((n, n)) < .5)
        K[np.arange(n), (np.arange(n) + 1) % n] += 10 ** rs.uniform(-1, .5, n)          # a cycle: irreducible
        R0 = abs(np.linalg.eigvals(K)).max()
        if not 1.3 < R0 < 12: continue
        N = int(tmax / h); a = (np.arange(N + 1) + .5) * h; lo = rs.uniform(0, 3, (n, n))
        lam = np.array([[(a > lo[i, j]) & (a < lo[i, j] + .3) for j in range(n)] for i in range(n)]) * np.exp(-c[None, :, None] * a)
        lam *= (K / (lam.sum(2) * h))[:, :, None]; L = int(3.4 / h); lam = lam[:, :, :L]
        st = rs.dirichlet([1, 1, 1], n); p, z = st[:, 0].copy(), st[:, 1].copy()
        first = rs.integers(n); amp, end = 10 ** rs.uniform(-3, .3), rs.uniform(.5, 4)    # infection reaches one city only
        J = np.zeros((n, N + 1)); X = np.zeros((3, n, N + 1)); low = 1.
        f = lambda p, z, F: (c * z - d * p - s * F * p, (1 - p - z + s * p) * F - c * z)
        for t in range(N + 1):
            k = min(t, L)
            F = np.einsum('ijk,jk->i', lam[:, :, :k], J[:, t - k:t][:, ::-1]) * h
            if t * h < end: F[first] += amp
            X[:, :, t] = p, z, F; J[:, t] = (1 - p - z + s * p) * F; low = min(low, p.min(), z.min(), (1 - p - z).min())
            k1 = f(p, z, F); k2 = f(p + h * k1[0], z + h * k1[1], F)
            p = p + h / 2 * (k1[0] + k2[0]); z = z + h / 2 * (k1[1] + k2[1])
        pE, zE, FE, uniq = equilibrium(c, d, s, K); E = np.array([pE, zE, FE])
        dev = lambda u, v: abs(X[:, :, int(u * N):int(v * N)] / E[:, :, None] - 1).max()
        res.append((dev(.9, 1), dev(.3, .4), R0, n, uniq, low, min(pE.min(), zE.min(), (1 - pE - zE).min(), FE.min())))
    res.sort(reverse=True); r = np.array(res)
    print(f"{runs} random networks with 2 to 4 cities to t = {tmax}: largest relative deviation in all cities, t in 30-40 %: {r[:, 1].max():.3g},",
          f"last tenth: {r[:, 0].max():.3g}, median {np.median(r[:, 0]):.1g}; two starts of the fixed point differ by {r[:, 4].max():.1g};",
          f"smallest fraction on the way {r[:, 5].min():.1g}, in an equilibrium {r[:, 6].min():.1g}")


run(300, 30)

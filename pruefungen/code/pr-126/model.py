"""Eigenes Modell zur Prüfung von PR 126. Nur aus dem Klartext geschrieben, nichts aus dem Repo übernommen."""
import numpy as np

KINDS = ["lin", "mm", "exp", "min"]


def g(kind, c, y):
    """Sättigung mit Steigung 1 in 0. `min` hat einen Knick."""
    return np.where(kind == 0, y, np.where(kind == 1, y / (1 + c * y),
           np.where(kind == 2, -np.expm1(-c * y) / c, np.minimum(y, 1 / c))))


class Net:
    def __init__(s, W, kind, c, gam, dlt, nu, mS, mI, mR):
        s.W, s.kind, s.c = W, kind, c
        s.gam, s.dlt, s.nu, s.mS, s.mI, s.mR = gam, dlt, nu, mS, mI, mR
        s.n = len(gam)
        s.a, s.r, s.e = mS + nu, gam + mI, dlt + mR
        s.closed = mS == 0

    def force(s, y):
        return (s.W * g(s.kind, s.c, np.maximum(y, 0)[None, :])).sum(1)

    def rhs(s, t, u):
        x, y, z = u.reshape(3, s.n)
        J = x * s.force(y)
        return np.concatenate([s.mS * (1 - x) - s.nu * x + s.dlt * z - J, J - s.r * y,
                               s.gam * y + s.nu * x - s.e * z])

    def city(s, F):
        """Gleichgewicht jeder Stadt bei festem Ansteckungsdruck F."""
        with np.errstate(all="ignore"):
            op = s.mS / (s.a + F - s.dlt * (s.gam * F / s.r + s.nu) / s.e)
        cl = 1 / (1 + F / s.gam + (F + s.nu) / s.dlt)
        x = np.where(s.closed, cl, op)
        y = x * F / s.r
        return x, y, (s.gam * y + s.nu * x) / s.e

    def R0(s):
        x0 = s.city(np.zeros(s.n))[0]
        return max(abs(np.linalg.eigvals(x0[:, None] * s.W / s.r[None, :])))

    def fix(s, F, it=200000):
        for _ in range(it):
            G = s.force(s.city(F)[1])
            if np.max(abs(G - F) / G) < 1e-14:
                break
            F = G
        return F

    def tau(s):
        p = s.r - s.e
        w = np.sqrt(p * p + 4 * s.gam * s.dlt)
        return np.where(p >= 0, (p + w) / (2 * s.gam), 2 * s.dlt / (w - p))

    def ratio(s):
        """k = (a - tau nu)/q1: (K) heißt k <= 1, (Z) heißt k <= 2 (nur offene Städte)."""
        t = s.tau()
        w = np.sqrt((s.r - s.e) ** 2 + 4 * s.gam * s.dlt)
        q1 = 2 * (s.r * s.e - s.gam * s.dlt) / (s.r + s.e + w)   # stabil gegen Auslöschung
        with np.errstate(all="ignore"):
            return np.where(s.closed, 0., (s.a - t * s.nu) / q1)

    def B(s, x, F):
        a, r, e, gd, dn = s.a, s.r, s.e, s.gam * s.dlt, s.dlt * s.nu
        with np.errstate(all="ignore"):
            M, L = a * e - dn, r * e - gd
            eps = np.minimum(a, np.minimum(r * M / L, (e * M + a * r * r + gd * (r + a + e)) / (r * r + e * e + 2 * gd)))
            P = s.mS / (a * x)
            hi = (F < eps * (1 + P)) & (F < 2 * (eps - a + a * P))
            return ~s.closed & np.where(P >= 1, hi, F < 2 * eps * P)

    def jac(s, u):
        h = 1e-7
        N = 3 * s.n
        A = np.empty((N, N))
        for j in range(N):
            d = np.zeros(N); d[j] = h * max(abs(u[j]), 1e-3)
            A[:, j] = (s.rhs(0, u + d) - s.rhs(0, u - d)) / (2 * d[j])
        return A


def lu(rng, lo, hi, n):
    return np.exp(rng.uniform(np.log(lo), np.log(hi), n))


def random_net(rng, n, types, R0=None, spread=1.5):
    s = 10.0 ** spread
    gam, dlt = lu(rng, 1 / s, s, n), lu(rng, 1 / s, s, n)
    nu = np.where(rng.random(n) < .4, 0, lu(rng, .01, 20, n))
    mS, mI, mR = lu(rng, .02, 5, n), lu(rng, .02, 5, n), lu(rng, .02, 5, n)
    for i, t in enumerate(types):
        if t == "closed":
            mS[i] = mI[i] = mR[i] = 0
        if t in ("Z", "K"):   # k vorgeben, mS daraus
            one = Net(np.ones((1, 1)), np.zeros((1, 1)), np.ones((1, 1)), *[v[i:i + 1] for v in (gam, dlt, nu, mS, mI, mR)])
            k0, t0 = one.ratio()[0], one.tau()[0]
            q1 = (one.a[0] - t0 * one.nu[0]) / k0
            for _ in range(200):
                k = (2.0 if rng.random() < .3 else rng.uniform(1.0001, 2)) if t == "Z" else rng.uniform(0, 1)
                m = k * q1 - nu[i] * (1 - t0)
                if m > 1e-3:
                    mS[i] = m * (1 - 1e-12); break
                nu[i] *= .5
    W = lu(rng, .05, 20, n * n).reshape(n, n) * (rng.random((n, n)) < .6)
    for i in range(n):
        W[i, (i + 1) % n] = max(W[i, (i + 1) % n], .05)   # Kreis: irreduzibel
    kind = rng.integers(0, 4, (n, n)); c = lu(rng, .3, 10, n * n).reshape(n, n)
    net = Net(W, kind, c, gam, dlt, nu, mS, mI, mR)
    if R0 is not None:
        net.W = W * (R0 / net.R0())
    return net

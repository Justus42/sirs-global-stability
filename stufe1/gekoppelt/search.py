"""Numerical search (a hint, not a proof). Usage: search.py SEED

Part 1: for random rates, how often is there (mu1, mu2) with V' < 0 ("form"), and how often
        (mu1, mu2, eta) with condition B ("B")? Positive control: rank one, equal gamma.
Part 2: attack on V' where B holds, using the weights closest to violating B.
"""
import sys
import time

import numpy as np
from scipy.optimize import minimize

np.seterr(all="ignore")
DIST = {"moderate": ((.1, 10), (.1, 10), (.1, 10)),
        "wide": ((.01, 100), (.1, 10), (.001, 10)),
        "slow": ((.1, 100), (.3, 3), (.001, .1))}
MU = np.array([0] + list(np.logspace(-4, -.03, 22)))
M1, M2 = [q.ravel() for q in np.meshgrid(MU, MU)]
ETA = (.03, .06, .1, .15, .2, .25, .3, .35, .4, .45, .5, .55, .6, .7, .8, .9)


def rates(rng, bounds, n):
    return np.exp(rng.uniform(*np.log(bounds), n))


def draw(rng, dist, mode):
    a, b, c = DIST[dist]
    while True:
        g, d, W = rates(rng, b, 2), rates(rng, c, 2), rates(rng, a, 4).reshape(2, 2)
        if mode.startswith(("rank one", "near")):
            W[1, 1] = W[0, 1] * W[1, 0] / W[0, 0]
        if mode in ("rank one, equal gamma", "equal gamma") or mode.startswith("near"):
            g[1] = g[0]
        if mode.startswith("near"):
            q = float(mode.split()[1]) / 100
            W, g = W * (1 + q * rng.uniform(-1, 1, (2, 2))), g * (1 + q * rng.uniform(-1, 1, 2))
        if max(abs(np.linalg.eigvals(W / g[:, None]))) > 1.05:
            return W, g, d


def setup(W, g, d):
    k = 1 + g / d
    y = 1 / k
    for _ in range(20000):  # monotone iteration from above
        G = W @ y
        new = G / (g + k * G)
        if np.max(np.abs(new - y) / new) < 1e-14:
            break
        y = new
    x = 1 - k * new
    p = np.array([x[1] * W[1, 0] * new[0], x[0] * W[0, 1] * new[1]])
    return x, new, g * new / d, p / (p @ new)


def form_ok(W, g, d):
    """V' maximised over z in closed form, on a grid of (h, share of city 1) and (mu1, mu2)."""
    x, y, z, p = setup(W, g, d)
    e = p[0] * y[0]
    hs = np.r_[np.logspace(-9, -1, 13), np.linspace(.12, 1.9, 40), np.linspace(2, max(p.sum(), 2.5), 15)]
    H, T = [q.ravel() for q in np.meshgrid(hs, np.r_[0, 1e-3, .02, np.linspace(.05, .95, 30), .98, .999, 1])]
    keep = (T * H <= p[0]) & ((1 - T) * H <= p[1])
    ang, r = np.linspace(0, 2 * np.pi, 24, endpoint=False), 1e-3 * min(e, 1 - e)
    H, T = np.r_[H[keep], 1 + r * np.cos(ang)][:, None], np.r_[T[keep], e + r * np.sin(ang)][:, None]
    w, tot = T - e, 0
    Y = [T * H / p[0] - y[0], (1 - T) * H / p[1] - y[1]]
    for i, mu in ((0, M1), (1, M2)):
        rho = T * W[i, 0] / p[0] + (1 - T) * W[i, 1] / p[1]
        k, m = d[i] * (g[i] + d[i]) / g[i], W[i, 0] / p[0] - W[i, 1] / p[1]
        c = x[i] * (-m * w + mu * (rho * H - W[i] @ y)) / (1 - mu)
        tot = tot + (1 - mu) * p[i] / x[i] * (4 * rho * H * k * Y[i] ** 2 + 4 * k * Y[i] * c - c * c) / (rho * H + k)
    return bool((tot.min(axis=0) > 0).any())


def margin_B(W, g, d, eta):
    """Smallest margin in condition B for all (mu1, mu2) of the grid; positive means B holds."""
    x, y, z, p = setup(W, g, d)
    e, b, I = p[0] * y[0], W / p, W @ y
    m, k = b[:, 0] - b[:, 1], d * (g + d) / g
    lam = np.array([1 - M1, 1 - M2])
    A = lam / (p * x)[:, None]
    unit, G = np.eye(4), np.ones(4)
    v = e * G - unit[0] - unit[2]
    out = np.full(len(M1), np.inf)
    s, w = eta / (1 - eta), (1 - e, -e)
    for j in (0, 1):
        F = np.zeros((len(M1), 4, 4))
        for i in (0, 1):
            F[:, i, i] += eta * A[i] * b[i, j]
            F[:, 2 + i, 2 + i] += A[i] * k[i]
            lin = (b[i, j] - lam[i] * I[i])[:, None] * G + (lam[i] * m[i])[:, None] * v
            F[:, i, :] += lin / 2
            F[:, :, i] += lin / 2
        D = np.sqrt(np.abs(np.einsum("nii->ni", F))) + 1e-300
        F = np.nan_to_num(F / D[:, :, None] / D[:, None, :], nan=-1e9, posinf=-1e9, neginf=-1e9)
        out = np.minimum(out, np.linalg.eigvalsh(F)[:, 0])
        for t in (0, 1):
            a = (e - s * w[t], 1 - e + s * w[t])
            L = [b[i, j] - lam[i] * I[i] + s * lam[i] * (b[i, t] - I[i]) for i in (0, 1)]
            q = sum(L[i] * a[i] - L[i] ** 2 / (4 * A[i] * k[i]) for i in (0, 1))
            q = q - np.maximum(0, lam[1] * m[1] - lam[0] * m[0]) * (s * w[t]) ** 2
            out = np.minimum(out, q / I.max())
    return out


def vdot(W, g, d, x, y, z, p, mu, Y, Z):
    """V' from the model equations, divided by the squared distance to the equilibrium."""
    X = 1 - Y - Z
    dy, dz = X * (Y @ W.T) - g * Y, g * Y - d * Z
    al = (1 - mu) * p / x
    val = (al * ((X - x) * (-dy - dz) + d / g * (Z - z) * dz)).sum(1) + (1 - 1 / (Y @ p)) * (dy @ p)
    return val / ((X - x) ** 2 + (Z - z) ** 2).sum(1)


def attack(rng, sysm, mu, n=60000):
    x, y, z, p = setup(*sysm)
    U = rng.dirichlet([1, 1, 1], (n, 2))
    Y, Z = U[:, :, 0].copy(), U[:, :, 1].copy()
    s = 10 ** rng.uniform(-10, 0, (n, 2))
    s[:n // 4] = s[:n // 4, :1]                      # both cities near y = 0 together
    Y *= s                                           # and separately
    Y[n // 4:n // 4 + 3000, 0] = 0                   # one city exactly free of infection
    Y[n // 4 + 3000:n // 4 + 6000, 1] = 0
    a = slice(n // 2, n // 2 + n // 4)               # z near z*
    Z[a] = np.clip(z + .1 * rng.normal(size=Z[a].shape), 0, 1 - Y[a])
    a = slice(n - n // 4, n)                         # near the equilibrium
    r = 10 ** rng.uniform(-5, 0, (n // 4, 1))
    Y[a] = np.clip(y + r * .2 * rng.normal(size=Y[a].shape), 0, 1)
    Z[a] = np.clip(z + r * .2 * rng.normal(size=Y[a].shape), 0, 1 - Y[a])
    val = vdot(*sysm, x, y, z, p, mu, Y, Z)
    i = np.argmax(val)
    sig = lambda q: 1 / (1 + np.exp(-q))
    f = lambda q: -vdot(*sysm, x, y, z, p, mu, sig(q[None, :2]), sig(q[None, 2:]) * sig(-q[None, :2]))[0] / abs(val[i])
    yy, zz = np.clip(Y[i], 1e-12, 1 - 1e-9), np.clip(Z[i] / (1 - Y[i]), 1e-9, 1 - 1e-9)
    res = minimize(f, np.log(np.r_[yy / (1 - yy), zz / (1 - zz)]), method="Nelder-Mead", options={"maxiter": 400})
    return max(val[i], -res.fun * abs(val[i]))


def main(seed):
    rng = np.random.default_rng(seed)
    modes = ("rank one, equal gamma", "rank one, different gamma", "equal gamma", "general", "near 5", "near 20")
    n = 40
    for dist in DIST:
        for mode in modes:
            S = [draw(rng, dist, mode) for _ in range(n)]
            f = sum(form_ok(*s) for s in S)
            b = sum(any((margin_B(*s, e) > 1e-9).any() for e in ETA) for s in S)
            print(f"{dist:9s} {mode:26s} form {f:3d}  B {b:3d}  of {n}", flush=True)
    t0, cases, bad, worst = time.time(), 0, 0, -np.inf
    while time.time() - t0 < 30:
        s = draw(rng, list(DIST)[cases % 3], "general")
        c = []
        for e in ETA:
            q = margin_B(*s, e)
            good = np.where(q > 1e-9)[0]
            if len(good):
                i = good[np.argmin(q[good])]
                c.append((q[i], M1[i], M2[i]))
        if c:
            cases += 1
            val = attack(rng, s, np.array(min(c)[1:]))
            bad, worst = bad + (val >= 0), max(worst, val)
    print(f"attack: {cases} systems with B, V' >= 0 found in {bad}, largest V'/distance^2 {worst:.2g}")


if __name__ == "__main__":
    main(int(sys.argv[1]))

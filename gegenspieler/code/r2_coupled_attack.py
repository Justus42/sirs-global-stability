"""Search for a state with V' >= 0 where condition B or B0 of SATZ.md (pull request 10) holds.

Usage: r2_coupled_attack.py SEED MINUTES. Floating point; every hit is recomputed with fractions.

Systems are drawn through their equilibrium (x*, y*, z*, W free, then gamma and delta follow), which reaches
every pair of cities with an endemic equilibrium. For fixed y, V' is a sum of two concave parabolas in z_1 and
z_2, so the maximum over z is taken in closed form. Only y_1, y_2 are searched: a grid in
(h, share of city 1) with both cities, or exactly one city, down to y = 0, then a local zoom.
The V' used here comes from the model equations, not from identity (1).
"""
import sys
import time
from fractions import Fraction as Q

import numpy as np

np.seterr(all="ignore")
R = (0, 1)


def system(W, x, y, z):
    """Arrays with the system index last."""
    I = [W[i][0] * y[0] + W[i][1] * y[1] for i in R]
    g = [x[i] * I[i] / y[i] for i in R]
    d = [g[i] * y[i] / z[i] for i in R]
    q = [x[1] * W[1][0] * y[0], x[0] * W[0][1] * y[1]]
    N = q[0] * y[0] + q[1] * y[1]
    p = [q[0] / N, q[1] / N]
    return dict(W=W, x=x, y=y, z=z, I=I, g=g, d=d, p=p, th=p[0] * y[0],
                b=[[W[i][j] / p[j] for j in R] for i in R])


def derived(S, lam):
    m = [S["b"][i][0] - S["b"][i][1] for i in R]
    P = [S["p"][i] * S["x"][i] for i in R]
    k = [S["d"][i] * (S["g"][i] + S["d"][i]) / S["g"][i] for i in R]
    A = [lam[i] / P[i] for i in R]
    return m, P, k, A, [A[i] * k[i] for i in R]


def holds_B1(S, lam, eta):
    m, _, _, A, K = derived(S, lam)
    ok = np.ones(np.shape(S["th"]), bool)
    n = ok.shape
    for j in R:
        H = np.zeros(n + (4, 4))
        v = [S["th"] - 1, S["th"], S["th"] - 1, S["th"]]
        for i in R:
            H[..., i, i] += eta * A[i] * S["b"][i][j]
            H[..., 2 + i, 2 + i] += K[i]
            for s in range(4):
                t = (S["b"][i][j] - lam[i] * S["I"][i] + v[s] * lam[i] * m[i]) / 2
                H[..., i, s] += t
                H[..., s, i] += t
        D = np.sqrt(np.abs(np.einsum("...ii->...i", H)))
        H = np.nan_to_num(H / D[..., :, None] / D[..., None, :], nan=-1, posinf=-1, neginf=-1)
        ok &= np.linalg.eigvalsh(H)[..., 0] > 1e-11
    return ok


def holds_B2(S, lam, eta, with_c=True, with_sigma=True):
    m, _, _, _, K = derived(S, lam)
    s, th = eta / (1 - eta), S["th"]
    c = np.maximum(0, lam[1] * m[1] - lam[0] * m[0]) if with_c else 0
    ok = np.ones(np.shape(th), bool)
    for j in R:
        for wl, l in ((1 - th, 0), (-th, 1)):
            r = (th - s * wl, 1 - th + s * wl)
            L = [S["b"][i][j] - lam[i] * S["I"][i] + with_sigma * s * lam[i] * (S["b"][i][l] - S["I"][i]) for i in R]
            ok &= sum(L[i] * r[i] - L[i] ** 2 / (4 * K[i]) for i in R) > c * s ** 2 * wl ** 2
    return ok


def holds_B0(S, f1=18, f2=24):
    m, P, k, _, _ = derived(S, (1, 1))
    M = np.maximum(abs(m[0]), abs(m[1]))
    kap = np.minimum(np.minimum(S["I"][0] / 2, k[0] / (4 * P[0])), np.minimum(S["I"][1] / 2, k[1] / (4 * P[1])))
    ok = f1 * M < kap
    for i in R:
        for j in R:
            ok &= f2 * M * P[i] < S["b"][i][j]
    return ok, [1 - kap / S["I"][i] for i in R]


def vdot(S, lam, Y, Z):
    """V' from the definition; also the sum of absolute values of its terms, for the rounding error."""
    h = S["p"][0] * Y[0] + S["p"][1] * Y[1]
    dh = [S["p"][i] * (Y[i] - S["y"][i]) for i in R]
    tot = size = 0
    for i in R:
        X = 1 - Y[i] - Z[i]
        inf = X * (S["W"][i][0] * Y[0] + S["W"][i][1] * Y[1])
        dy, dz = inf - S["g"][i] * Y[i], S["g"][i] * Y[i] - S["d"][i] * Z[i]
        al = lam[i] * S["p"][i] / S["x"][i]
        u = al * (X - S["x"][i])
        w = al * S["d"][i] / S["g"][i] * (Z[i] - S["z"][i])
        f = (dh[0] + dh[1]) / h * S["p"][i]
        tot = tot - u * (dy + dz) + w * dz + f * dy
        size = size + abs(u) * (inf + S["d"][i] * Z[i]) + abs(w) * (S["g"][i] * Y[i] + S["d"][i] * Z[i]) \
            + abs(f) * (inf + S["g"][i] * Y[i])
    return tot, size


def best_z(S, lam, Y):
    """argmax over z_i in [0, 1 - y_i]; d V'/d z_i is linear in z_i, taken from the definition."""
    h = S["p"][0] * Y[0] + S["p"][1] * Y[1]
    out = []
    for i in R:
        F = S["W"][i][0] * Y[0] + S["W"][i][1] * Y[1]
        g, d, x, z = S["g"][i], S["d"][i], S["x"][i], S["z"][i]
        X0 = 1 - Y[i]                      # x = X0 - Z, x' = -(X0 - Z) F + d Z
        # lam/x [ (X0-Z-x)(-(X0-Z)F + dZ) + d/g (Z-z)(gY - dZ) ] + (1-1/h)(X0-Z)F
        a = lam[i] / x
        quad = a * (-F - d - d * d / g)
        lin = a * (2 * X0 * F - x * F + d * (X0 - x) + d * Y[i] + d * d * z / g) - (1 - 1 / h) * F
        out.append(np.clip(-lin / (2 * quad), 0, X0))
    return out


def grid(S):
    """Points y, shape (points, systems)."""
    th, p = S["th"], S["p"]
    hs = np.r_[10.0 ** np.arange(-12, -1), np.linspace(.03, .97, 20), 1.0, np.linspace(1.03, 2, 12)]
    sh = np.r_[0, 1e-9, 1e-6, 1e-4, 1e-2, np.linspace(.04, .96, 24), .99, 1 - 1e-4, 1 - 1e-6, 1 - 1e-9, 1]
    H, T = [q.ravel()[:, None] for q in np.meshgrid(hs, sh)]
    H, T = H + 0 * th, T + 0 * th
    up = np.linspace(0, 1, 9)              # large y: a grid of the square [0,1]^2 itself
    A, B = [q.ravel()[:, None] + 0 * th for q in np.meshgrid(up, up)]
    ph = np.linspace(0, 2 * np.pi, 24, endpoint=False)
    e = (np.array([1e-1, 1e-2, 1e-3])[:, None] * np.ones(24)).ravel()[:, None]
    ph = np.tile(ph, 3)[:, None]
    Y0 = np.concatenate([np.minimum(T * H / p[0], 1), A[1:], S["y"][0] * (1 + e * np.cos(ph))])
    Y1 = np.concatenate([np.minimum((1 - T) * H / p[1], 1), B[1:], S["y"][1] * (1 + e * np.sin(ph))])
    return np.minimum(Y0, 1), np.minimum(Y1, 1)


def attack(S, lam, rng, zoom=12):
    """Largest V' relative to rounding size, and the state, per system."""
    def score(Y):
        Z = best_z(S, lam, Y)
        v, s = vdot(S, lam, Y, Z)
        far = sum(abs(Y[i] / S["y"][i] - 1) + abs(Z[i] / S["z"][i] - 1) for i in R)
        r = np.where((far > 1e-5) & (Y[0] + Y[1] > 0), v / s, -np.inf)
        return np.nan_to_num(r, nan=-np.inf), Z
    Y = grid(S)
    r, Z = score(Y)
    n = np.arange(r.shape[1])
    top = np.argpartition(-r, 6, axis=0)[:6]
    Yb = [Y[i][top, n] for i in R]
    rb, Zb = r[top, n], [Z[i][top, n] for i in R]
    width = .3
    for _ in range(zoom):
        c = [np.clip(Yb[i][None] * np.exp(width * rng.normal(size=(12,) + rb.shape)), 0, 1) for i in R]
        rc, Zc = score([q.reshape(-1, len(n)) for q in c])
        rc, Zc = rc.reshape(c[0].shape), [q.reshape(c[0].shape) for q in Zc]
        k = rc.argmax(0)[None]
        new = np.take_along_axis(rc, k, 0)[0]
        up = new > rb
        for i in R:
            Yb[i] = np.where(up, np.take_along_axis(c[i], k, 0)[0], Yb[i])
            Zb[i] = np.where(up, np.take_along_axis(Zc[i], k, 0)[0], Zb[i])
        rb = np.where(up, new, rb)
        width *= .75
    k = rb.argmax(0)
    return rb[k, n], [Yb[i][k, n] for i in R], [Zb[i][k, n] for i in R]


def exact_positive(S, lam, Y, Z, n):
    """V' > 0 at a legal state, in exact arithmetic on the floating point numbers taken as fractions."""
    q = lambda a: Q(float(a[n]))
    W = [[q(S["W"][i][j]) for j in R] for i in R]
    y, z = [q(S["y"][i]) for i in R], [q(S["z"][i]) for i in R]
    x = [1 - y[i] - z[i] for i in R]
    T = system(W, x, y, z)
    Ys, Zs = [q(Y[i]) for i in R], [q(Z[i]) for i in R]
    Zs = [min(max(Zs[i], Q(0)), 1 - Ys[i]) for i in R]
    v, _ = vdot(T, [q(lam[i]) for i in R], Ys, Zs)
    return v > 0


def draw(rng, n, kind):
    """x*, z*, W log-uniform in wide ranges. kind: free, near (rank one with equal gamma, perturbed), zero (W_ii = 0)."""
    lo = rng.uniform(-6, 3, (3, 2, n)) * np.log(10) / 3 * rng.choice([1, .3], n)
    u = np.exp(lo) / np.exp(lo).sum(0)
    x, y, z = u
    x = 1 - y - z
    if kind == "near":
        p = np.exp(rng.uniform(-3, 3, (2, n)))
        a = y / x                           # gamma equal means a_i proportional to y_i/x_i
        q = 10 ** rng.uniform(-4, .3, n)
        W = a[:, None] * p[None] * np.exp(q * rng.uniform(-1, 1, (2, 2, n)))
    else:
        W = np.exp(rng.uniform(-3, 3, (2, 2, n)))
    if kind == "zero":
        i = rng.integers(0, 3, n)
        W[0, 0] = np.where(i != 1, 0, W[0, 0])
        W[1, 1] = np.where(i != 0, 0, W[1, 1])
    return system(W, x, y, z)


def pick(S, k):
    f = lambda v: [f(u) for u in v] if isinstance(v, (list, tuple)) else np.asarray(v)[..., k]
    return {a: ([[S["W"][i][j][k] for j in R] for i in R] if a == "W" else f(v)) for a, v in S.items()}


def weights(rng, n, S):
    """lambda = 1 - mu, eta. Half of the draws use mu_i I_i of the same size, as the proof suggests; some mu < 0."""
    mu = 10 ** rng.uniform(-4, 0, (2, n))
    same = rng.random(n) < .6
    kap = 10 ** rng.uniform(-4, 0, n) * np.minimum(S["I"][0], S["I"][1])
    mu = np.where(same, [kap / S["I"][0], kap / S["I"][1]], mu)
    mu *= np.where(rng.random((2, n)) < .1, -1, 1)
    return 1 - np.minimum(mu, .999), 1 / (1 + np.exp(-rng.uniform(-6, 3, n)))


def edge(S, lam, eta, rng, test):
    """Move the weights at random while the condition stays true and one more step breaks it: ends near the boundary."""
    size = .5
    for _ in range(25):
        l2 = 1 - (1 - lam) * np.exp(size * rng.normal(size=lam.shape))
        e2 = 1 / (1 + (1 / eta - 1) * np.exp(size * rng.normal(size=eta.shape)))
        ok = test(S, l2, e2) & (l2 > 0).all(0)
        lam, eta = np.where(ok, l2, lam), np.where(ok, e2, eta)
        size *= .85
    return lam, eta


def run(name, rng, make, seconds, batch=400):
    """make(rng) returns (system, lam) fulfilling some condition. Counts systems, hits, exact hits."""
    t0, total, hits, exact, worst = time.time(), 0, 0, 0, -np.inf
    while time.time() - t0 < seconds:
        S, lam = make(rng)
        n = len(S["th"])
        for s in range(0, n, batch):
            k = slice(s, s + batch)
            T, lk = pick(S, k), [lam[0][k], lam[1][k]]
            if len(T["th"]) == 0:
                continue
            r, Y, Z = attack(T, lk, rng)
            total += len(r)
            worst = max(worst, r.max())
            for q in np.where(r > 1e-13)[0]:
                hits += 1
                if exact < 200:
                    exact += exact_positive(T, lk, Y, Z, q)
    print(f"{name:58s} systems {total:7d}  hits {hits:6d}  exact {exact:4d}{'+' if exact >= 200 else ' '}"
          f" largest V'/size {worst:.2g}", flush=True)
    return hits


def with_condition(kind, test, near_edge=False, n=200000, keep=3000):
    def make(rng):
        S = draw(rng, n, kind)
        lam, eta = weights(rng, n, S)
        k = np.where(test(S, lam, eta))[0][:keep]
        S, lam, eta = pick(S, k), lam[:, k], eta[k]
        if near_edge and len(k):
            lam, eta = edge(S, lam, eta, rng, test)
        return S, lam
    return make


def with_B0(f1, f2, n=200000, keep=3000, lower=0):
    def make(rng):
        S = draw(rng, n, "near")
        ok, lam = holds_B0(S, f1, f2)
        if lower:
            ok &= ~holds_B0(S, f1 * lower, f2 * lower)[0]
        k = np.where(ok)[0][:keep]
        return pick(S, k), np.array([lam[0][k], lam[1][k]])
    return make


if __name__ == "__main__":
    rng, minutes = np.random.default_rng(int(sys.argv[1])), float(sys.argv[2])
    B = lambda S, l, e: holds_B1(S, l, e) & holds_B2(S, l, e)
    print("Controls, violations must be found:")
    c = 5
    found = [
        run("any weights, no condition", rng, with_condition("free", lambda S, l, e: e > 0), c),
        run("only (B1)", rng, with_condition("near", holds_B1), c),
        run("only (B2)", rng, with_condition("near", holds_B2), c),
        run("mu = 0 outside rank one", rng, lambda r: (lambda S: (S, np.ones((2, 3000))))(draw(r, 3000, "near")), c),
        run("B0 with 18, 24 replaced by 0.2, 0.2", rng, with_B0(.2, .2), c)]
    if not all(found):
        sys.exit("control failed")
    print("Weaker conditions, violations possible but not required:")
    run("B without the term c", rng, with_condition("near", lambda S, l, e: holds_B1(S, l, e) & holds_B2(S, l, e, False), True), c)
    run("B without sigma in L", rng, with_condition("near", lambda S, l, e: holds_B1(S, l, e) & holds_B2(S, l, e, True, False), True), c)
    run("B0 with factors 2, 2", rng, with_B0(2, 2), c)
    print("Attack, a hit would refute the theorem:")
    s = minutes * 60 / 7
    run("Theorem 2, near rank one", rng, with_condition("near", B), s)
    run("Theorem 2, near rank one, edge of B", rng, with_condition("near", B, True), 2 * s)
    run("Theorem 2, free W", rng, with_condition("free", B), s)
    run("Theorem 2, free W, edge of B", rng, with_condition("free", B, True), s)
    S = draw(rng, 400000, "zero")
    print("W_11 = 0 or W_22 = 0: B holds in", int(B(S, *weights(rng, 400000, S)).sum()), "of 400000 (see r2_coupled_exact.py, D)")
    run("Theorem 1", rng, with_B0(18, 24), s)
    run("Theorem 1, within 10 % of the edge of B0", rng, with_B0(18, 24, lower=1.1), s)

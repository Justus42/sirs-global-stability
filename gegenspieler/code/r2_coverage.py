"""How many random rates fulfil the conditions of pull request 10 (B0, B) and pull request 9 (Q, 3/4 rule)?

Usage: r2_coverage.py DIST. Rates log-uniform in the boxes below, W full, only R0 > 1. Floating point.
B is an existence statement in (mu_1, mu_2, eta); it is searched, so its count is a lower bound.
"form" asks for (mu_1, mu_2) without a violating state on a grid, so its count is an estimate from above.
"""
import sys

import numpy as np

import r2_coupled_attack as at

R = (0, 1)
BOX = {"moderate": ((.1, 10), (.1, 10), (.1, 10)), "wide": ((.01, 100), (.1, 10), (.001, 10)),
       "slow": ((.1, 100), (.3, 3), (.001, .1)), "extreme": ((.001, 1000), (.01, 100), (.0001, .1))}


def rates(rng, dist, n):
    lu = lambda b, s: np.exp(rng.uniform(*np.log(b), s))
    W, g, d = lu(BOX[dist][0], (2, 2, 4 * n)), lu(BOX[dist][1], (2, 4 * n)), lu(BOX[dist][2], (2, 4 * n))
    M = W / g[:, None]
    t, det = M[0, 0] + M[1, 1], M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]
    k = np.where(t / 2 + np.sqrt(np.maximum(t * t / 4 - det, 0)) > 1)[0][:n]
    return W[..., k], g[:, k], d[:, k]


def equilibrium(W, g, d):
    """Newton from above on y - Phi(y), Phi increasing and concave, so the iteration decreases to y*."""
    kk = 1 + g / d
    y = 1 / kk
    for _ in range(200):
        f = np.einsum("ijn,jn->in", W, y)
        q = g + kk * f
        J = np.eye(2)[..., None] - W * (g / q ** 2)[:, None]
        r = y - f / q
        D = J[0, 0] * J[1, 1] - J[0, 1] * J[1, 0]
        y = y - np.array([J[1, 1] * r[0] - J[0, 1] * r[1], J[0, 0] * r[1] - J[1, 0] * r[0]]) / D
    f = np.einsum("ijn,jn->in", W, y)
    return 1 / (1 + f / g + f / d), y, g * y / d


def margin(S, lam, eta):
    """Smallest normalised margin of B; positive means B holds."""
    m, _, _, A, K = at.derived(S, lam)
    s, th = eta / (1 - eta), S["th"]
    c = np.maximum(0, lam[1] * m[1] - lam[0] * m[0])
    out = np.full(np.shape(eta), np.inf)
    for j in R:
        H, v = np.zeros(out.shape + (4, 4)), [th - 1, th, th - 1, th]
        for i in R:
            H[..., i, i] += eta * A[i] * S["b"][i][j]
            H[..., 2 + i, 2 + i] += K[i]
            for q in range(4):
                t = (S["b"][i][j] - lam[i] * S["I"][i] + v[q] * lam[i] * m[i]) / 2
                H[..., i, q] += t
                H[..., q, i] += t
        D = np.sqrt(np.abs(np.einsum("...ii->...i", H)))
        H = np.nan_to_num(H / D[..., :, None] / D[..., None, :], nan=-1, posinf=-1, neginf=-1)
        out = np.minimum(out, np.linalg.eigvalsh(H)[..., 0])
        for wl, l in ((1 - th, 0), (-th, 1)):
            r = (th - s * wl, 1 - th + s * wl)
            L = [S["b"][i][j] - lam[i] * S["I"][i] + s * lam[i] * (S["b"][i][l] - S["I"][i]) for i in R]
            pos = sum(np.abs(L[i] * r[i]) + L[i] ** 2 / (4 * K[i]) for i in R) + c * s ** 2 * wl ** 2
            out = np.minimum(out, (sum(L[i] * r[i] - L[i] ** 2 / (4 * K[i]) for i in R) - c * (s * wl) ** 2) / pos)
    return np.nan_to_num(out, nan=-1)


def best_B(S, rng, starts=300, steps=60, keep=6):
    """Random starts, then a random hill climb, per system."""
    n = len(S["th"])
    best = np.full((keep, n), -9.)
    par = np.zeros((keep, 3, n))
    def decode(u):                      # u = (log10|mu1|, log10|mu2|, logit eta), mu > 0
        return 1 - np.minimum(10 ** u[0:2], .9999), 1 / (1 + np.exp(-u[2]))
    for _ in range(starts):
        u = np.array([rng.uniform(-4, 0, n), rng.uniform(-4, 0, n), rng.uniform(-6, 3, n)])
        m, k = margin(S, *decode(u)), best.argmin(0)
        up = m > best[k, np.arange(n)]
        best[k[up], np.arange(n)[up]], par[k[up], :, np.arange(n)[up]] = m[up], u[:, up].T
    size = .5
    for _ in range(steps):
        for q in range(keep):
            for _ in range(3):
                u = par[q] + size * rng.normal(size=(3, n))
                u[:2] = np.minimum(u[:2], -1e-5)
                m = margin(S, *decode(u))
                up = m > best[q]
                best[q], par[q] = np.where(up, m, best[q]), np.where(up, u, par[q])
        size *= .93
    return best.max(0)


def form(S, grid=18):
    """Some (mu_1, mu_2) without a violating state among the grid states of the attack program."""
    n, mus = len(S["th"]), np.r_[0, 10 ** np.linspace(-3.5, -.02, grid)]
    ok, Y = np.zeros(n, bool), at.grid(S)
    for a in mus:
        for b in mus:
            k = np.where(~ok)[0]
            if len(k) == 0:
                return ok
            T, lam, Yk = at.pick(S, k), np.array([[1 - a] * len(k), [1 - b] * len(k)]), [Y[0][:, k], Y[1][:, k]]
            v, s = at.vdot(T, lam, Yk, at.best_z(T, lam, Yk))
            ok[k] = (v / s < 1e-12).all(0)
    return ok


def Q_values(W, g, d, x, y, z):
    return [x[i] * z[i] * W[i, 1 - i] * y[1 - i] / ((g[i] + d[i]) * (1 - z[i]) * y[i]) for i in R]


if __name__ == "__main__":
    dist, n = sys.argv[1], 2000
    rng = np.random.default_rng(7)
    W, g, d = rates(rng, dist, n)
    x, y, z = equilibrium(W, g, d)
    res = np.abs(x + y + z - 1).max(), np.abs(x * np.einsum("ijn,jn->in", W, y) / (g * y) - 1).max()
    S = at.system([[W[0, 0], W[0, 1]], [W[1, 0], W[1, 1]]], [x[0], x[1]], [y[0], y[1]], [z[0], z[1]])
    # Control: rank one with equal gamma must be found by the search for B in every case.
    Wr = W.copy()
    Wr[1, 1] = W[0, 1] * W[1, 0] / W[0, 0]
    gr = np.array([g[0], g[0]])
    k = np.where((Wr[0, 0] + Wr[1, 1]) / g[0] > 1.0)[0][:300]
    xr, yr, zr = equilibrium(Wr[..., k], gr[:, k], d[:, k])
    C = at.system([[Wr[0, 0, k], Wr[0, 1, k]], [Wr[1, 0, k], Wr[1, 1, k]]], list(xr), list(yr), list(zr))
    control = (best_B(C, rng, 100, 40) > 1e-9).sum()
    b0, b = at.holds_B0(S)[0], best_B(S, rng) > 1e-9
    f = form(at.pick(S, slice(0, 500)))
    q = Q_values(W, g, d, x, y, z)
    c9 = (q[0] + q[1] / 4 <= 1) & (q[1] + q[0] / 4 <= 1)
    r34, r1 = (d >= .75 * g).all(0), (d > g).all(0)
    alone = np.array([W[0, 0] > g[0], W[1, 1] > g[1]]).all(0)
    print(f"{dist:9s} n {n} residual {max(res):.1e} control {control}/{len(k)} | PR10: B0 {b0.sum()} B {b.sum()} "
          f"(first 500: B {b[:500].sum()}, form {f.sum()}) | PR9: Q {c9.sum()} 3/4 {r34.sum()} delta>gamma {r1.sum()} | "
          f"B without Q {(b & ~c9).sum()} union {(b | c9).sum()} | B and not both cities endemic alone {(b & ~alone).sum()} "
          f"| Q not both alone {(c9 & ~alone).sum()}", flush=True)

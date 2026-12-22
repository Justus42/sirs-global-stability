"""Attack on stufe1/klassisch/SATZ.md (pull request 9), written from the text of the theorem.

A  the formula for V', symbolically, with a tampered control
B  search for V' >= 0 under the condition Q_1 + Q_2/4 <= 1, Q_2 + Q_1/4 <= 1, also at its edge
C  convergence for starts with infection in one city only (simulation, a hint)
"""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

import r2_coupled_attack as at
import r2_coverage as cov

np.seterr(all="ignore")
R = (0, 1)


def part_A():
    W = [[sp.Symbol(f"W{i}{j}", positive=True) for j in R] for i in R]
    x, y = ([sp.Symbol(f"{n}{i}", positive=True) for i in R] for n in "xy")
    Y, Z = ([sp.Symbol(f"{n}{i}", positive=True) for i in R] for n in "YZ")
    z = [1 - x[i] - y[i] for i in R]
    F0 = [W[i][0] * y[0] + W[i][1] * y[1] for i in R]
    F = [W[i][0] * Y[0] + W[i][1] * Y[1] for i in R]
    g = [x[i] * F0[i] / y[i] for i in R]
    d = [g[i] * y[i] / z[i] for i in R]
    c = [W[1][0] * y[0] * (1 - z[1]), W[0][1] * y[1] * (1 - z[0])]
    X = [1 - Y[i] - Z[i] for i in R]
    dy, dz = [X[i] * F[i] - g[i] * Y[i] for i in R], [g[i] * Y[i] - d[i] * Z[i] for i in R]
    left = sum(c[i] / x[i] * ((X[i] - x[i]) * (-dy[i] - dz[i]) + d[i] / g[i] * (Z[i] - z[i]) * dz[i])
               + c[i] * (1 - y[i] / Y[i]) * dy[i] for i in R)
    Q = [x[i] * z[i] * W[i][1 - i] * y[1 - i] / ((g[i] + d[i]) * (1 - z[i]) * y[i]) for i in R]
    kap = W[0][1] * W[1][0] * y[0] * y[1] * (1 - z[0]) * (1 - z[1])
    G, t = [(1 - Z[i]) / (1 - z[i]) for i in R], Y[1] * y[0] / (y[1] * Y[0])
    for name, s in (("formula", 1), ("tampered", 2)):
        right = kap * (G[0] * (1 - t) + G[1] * (1 - 1 / t) - s * (1 - G[0]) ** 2 / Q[0] - (1 - G[1]) ** 2 / Q[1]) \
            - sum(c[i] / x[i] * (X[i] - x[i]) ** 2 * F[i] for i in R)
        print(f"A {name} equals V':", sp.expand(sp.fraction(sp.together(left - right))[0]) == 0)


def vdot(S, Y, Z):
    c = [S["W"][1][0] * S["y"][0] * (1 - S["z"][1]), S["W"][0][1] * S["y"][1] * (1 - S["z"][0])]
    tot = size = 0
    for i in R:
        X = 1 - Y[i] - Z[i]
        inf = X * (S["W"][i][0] * Y[0] + S["W"][i][1] * Y[1])
        g, d = S["g"][i], S["d"][i]
        dy, dz = inf - g * Y[i], g * Y[i] - d * Z[i]
        u, w = c[i] / S["x"][i] * (X - S["x"][i]), c[i] * d / (S["x"][i] * g) * (Z[i] - S["z"][i])
        f = c[i] * (Y[i] - S["y"][i]) / Y[i]
        tot = tot - u * (dy + dz) + w * dz + f * dy
        size = size + (abs(u) + abs(f)) * (inf + g * Y[i]) + (abs(u) + abs(w)) * (g * Y[i] + d * Z[i])
    return tot, size


def attack(S, rng, n=4000):
    """Best z in closed form (V' is a concave parabola in each z_i); random y, both or one city near 0, then zoom."""
    N = len(S["th"])
    y0 = 10 ** rng.uniform(-10, 0, (n, N))
    t = np.exp(rng.normal(0, 1.5, (n, N)))
    Y = [np.minimum(y0, 1), np.where(rng.random((n, N)) < .7, np.minimum(y0 * t * S["y"][1] / S["y"][0], 1), 10 ** rng.uniform(-10, 0, (n, N)))]
    def score(Y):
        Z = []
        for i in R:
            F = S["W"][i][0] * Y[0] + S["W"][i][1] * Y[1]
            g, d, x, z, X0 = S["g"][i], S["d"][i], S["x"][i], S["z"][i], 1 - Y[i]
            quad = (-F - d - d * d / g) / x
            lin = (2 * X0 * F - x * F + d * (X0 - x) + d * Y[i] + d * d * z / g) / x - (1 - S["y"][i] / Y[i]) * F
            Z.append(np.clip(-lin / (2 * quad), 0, X0))
        v, s = vdot(S, Y, Z)
        far = sum(abs(Y[i] / S["y"][i] - 1) + abs(Z[i] / S["z"][i] - 1) for i in R)
        return np.nan_to_num(np.where(far > 1e-5, v / s, -np.inf), nan=-np.inf), Z
    r, Z = score(Y)
    k, a = r.argmax(0), np.arange(N)
    b, Yb, Zb, w = r[k, a], [q[k, a] for q in Y], [q[k, a] for q in Z], .5
    for _ in range(40):
        c = [np.minimum(Yb[i] * np.exp(w * rng.normal(size=(40, N))), 1) for i in R]
        r, Z = score(c)
        k = r.argmax(0)
        up = r[k, a] > b
        b = np.where(up, r[k, a], b)
        Yb, Zb = [np.where(up, c[i][k, a], Yb[i]) for i in R], [np.where(up, Z[i][k, a], Zb[i]) for i in R]
        w *= .85
    return b


def part_B(rng):
    names = {"control, max(Q_1 + Q_2/4, ..) in [1.5, 4]": (1.5, 4), "condition holds": (0, 1), "edge, value in [0.97, 1]": (.97, 1)}
    for name, (lo, hi) in names.items():
        hits = tot = 0
        while tot < 2000:
            S = at.draw(rng, 200000, "free")
            q = [S["x"][i] * S["z"][i] * S["W"][i][1 - i] * S["y"][1 - i] / ((S["g"][i] + S["d"][i]) * (1 - S["z"][i]) * S["y"][i]) for i in R]
            top = np.maximum(q[0] + q[1] / 4, q[1] + q[0] / 4)
            k = np.where((top > lo) & (top <= hi))[0][:250]
            r = attack(at.pick(S, k), rng)
            hits, tot = hits + (r > 1e-12).sum(), tot + len(k)
        print(f"B {name}: V' > 0 in {hits} of {tot} systems", flush=True)


def part_C(rng):
    """Logarithms of y after a short first piece, so that deep troughs neither vanish nor turn negative."""
    for dist in ("moderate", "wide"):
        worst, late, runs, failed = 0, 0, 0, 0
        W, g, d = cov.rates(rng, dist, 400)
        x, y, z = cov.equilibrium(W, g, d)
        q = cov.Q_values(W, g, d, x, y, z)
        for k in np.where((q[0] + q[1] / 4 <= 1) & (q[1] + q[0] / 4 <= 1))[0][:20]:
            w, gg, dd = W[..., k], g[:, k], d[:, k]
            def plain(t, s):
                return np.r_[(1 - s[:2] - s[2:]) * (w @ s[:2]) - gg * s[:2], gg * s[:2] - dd * s[2:]]
            def logs(t, s):
                v, r = np.exp(s[:2]), np.exp(s[1] - s[0])     # the ratio stays finite when both y underflow
                f = np.array([w[0, 0] + w[0, 1] * r, w[1, 0] / r + w[1, 1]])
                return np.r_[(1 - v - s[2:]) * f - gg, gg * v - dd * s[2:]]
            e, h = np.r_[np.log(y[:, k]), z[:, k]], 1e-6 * np.eye(4)
            J = np.array([(logs(0, e + v) - logs(0, e - v)) / 2e-6 for v in h])
            slow = -np.linalg.eigvals(J).real.max()           # slowest rate at the equilibrium sets the time span
            for start in ([1e-3, 0, 0, 0], [0, 1e-3, 0, 1 - 1e-3], [1e-3, 0, 0, 1]):
                a = solve_ivp(plain, (0, 1e-3 / max(w.max(), gg.max())), start, "RK45", rtol=1e-10, atol=1e-30).y[:, -1]
                late += a[:2].min() <= 0
                s = solve_ivp(logs, (0, 40 / slow), np.r_[np.log(a[:2]), a[2:]], "Radau", rtol=1e-7, atol=1e-9)
                end = np.r_[np.exp(s.y[:2, -1]), s.y[2:, -1]]
                runs, failed = runs + 1, failed + (not s.success)
                worst = max(worst, np.abs(end - np.r_[y[:, k], z[:, k]]).max())
        print(f"C {dist}, start in one city only (also with the other city fully immune): {runs} runs, {failed} failed, "
              f"y_i <= 0 just after the start in {late}, largest final distance {worst:.1e}", flush=True)


if __name__ == "__main__":
    part_A()
    part_B(np.random.default_rng(1))
    part_C(np.random.default_rng(2))

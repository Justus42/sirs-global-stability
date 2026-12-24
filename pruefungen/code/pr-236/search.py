"""Search for counterexamples to pull request 236. Own program, written from the text of SATZ.md. Usage: search.py PART [seed]
PART: vdot (V' on random networks and states), climb (maximise V'), wide (the same, extreme rates), eig (unstable equilibria), sim0, sim1, sim2 (trajectories for R0 > 1, = 1, < 1).
Every V' > 0 in double precision is computed again with 60 digits; only what survives counts."""
import sys

import numpy as np
import mpmath as mp
from scipy.integrate import solve_ivp
from scipy.optimize import minimize


def rho(W, r):
    return np.abs(np.linalg.eigvals(W / r)).max()


def equilibrium(W, g, m, D):
    """D has one row per stage. Returns x, y, z (rows)."""
    r, q, prev = g + m, [], g
    ratio = np.ones_like(g)
    for d in D:
        ratio = ratio * prev / (d + m)
        q.append(ratio)
        prev = d
    q = np.array(q)
    T = 1 + q.sum(0)
    f = W @ (1 / T)                                     # monotone iteration from above, then Newton in f
    for _ in range(300):
        f = W @ (f / (r + T * f))
    for _ in range(30):
        F = f - W @ (f / (r + T * f))
        f = f - np.linalg.solve(np.eye(len(g)) - W * (r / (r + T * f) ** 2), F)
    y = f / (r + T * f)
    return r / (r + T * f), y, q * y


def rhs(W, g, m, D, x, y, z):
    inc = x * (y @ W.T)
    dz, prev = [], g * y
    for k, d in enumerate(D):
        dz.append(prev - (d + m) * z[..., k, :])
        prev = d * z[..., k, :]
    return m * (1 - x) + prev - inc, inc - (g + m) * y, np.stack(dz, -2)


def network(rng, n, stages=2, kind="mixed", R=None, spreads=(0.5, 1.5, 3.0)):
    sp = rng.choice(spreads)
    g, D = np.exp(rng.normal(0, sp, n)), np.exp(rng.normal(-1, sp, (stages, n)))
    m = np.exp(rng.normal(-1, sp, n))
    if kind == "mixed":
        t = rng.integers(0, 4, n)
        m[t == 0] = 0                                   # closed city
        D[-1, t == 1] = 0                               # lifelong second stage
        m[t == 2] *= 1e-3                               # almost closed
    W = np.exp(rng.normal(0, sp, (n, n))) * (rng.random((n, n)) < rng.choice([0.0, 0.4, 1.0]))
    p = rng.permutation(n)
    for i in range(n):                                  # a directed ring makes W irreducible
        W[p[i], p[(i + 1) % n]] += np.exp(rng.normal(0, sp))
    R = 1 + 10 ** rng.uniform(-2, 1.5) if R is None else R
    return W * R / rho(W, g + m), g, m, D


def cvec(X, W, Y):
    """c with equal row and column sums of c_i X_i W_ij Y_j: stationary vector by elimination without subtractions."""
    B = X[:, None] * W * Y
    P = B / B.sum(1, keepdims=True)
    n = len(X)
    for k in range(n - 1, 0, -1):
        P[:k, k] /= P[k, :k].sum()
        P[:k, :k] += np.outer(P[:k, k], P[k, :k])
    p = np.ones(n)
    for k in range(1, n):
        p[k] = p[:k] @ P[:k, k]
    c = p / B.sum(1)
    return c / c.sum()


def precise(W, g, m, D, st, old=False):
    """The same ratio with 60 digits, network of any size, written without the functions above."""
    with mp.workdps(60):
        n = len(g)
        w = mp.matrix(W.tolist())
        g, m, a, b = ([mp.mpf(float(t)) for t in v] for v in (g, m, D[0], D[1]))
        r = [p + q for p, q in zip(g, m)]
        q1 = [g[i] / (a[i] + m[i]) for i in range(n)]
        q2 = [q1[i] * a[i] / (b[i] + m[i]) for i in range(n)]
        T = [1 + q1[i] + q2[i] for i in range(n)]
        f = mp.matrix(equilibrium(W, *[np.array([float(t) for t in v]) for v in (g, m)], D)[1].tolist())
        f = w * f
        for _ in range(12):
            F = f - w * mp.matrix([f[i] / (r[i] + T[i] * f[i]) for i in range(n)])
            J = mp.matrix(n, n)
            for i in range(n):
                for j in range(n):
                    J[i, j] = (i == j) - w[i, j] * r[j] / (r[j] + T[j] * f[j]) ** 2
            f = f - mp.lu_solve(J, F)
        Y = [f[i] / (r[i] + T[i] * f[i]) for i in range(n)]
        E = [[r[i] / (r[i] + T[i] * f[i]), Y[i], q1[i] * Y[i], q2[i] * Y[i]] for i in range(n)]
        assert min(min(e) for e in E) >= 0 and min(Y) > 0
        B = mp.matrix(n, n)                             # column sum - row sum = 0, first c set to one
        for i in range(n):
            for j in range(n):
                B[j, i] += E[i][0] * w[i, j] * Y[j]
                B[i, i] -= E[i][0] * w[i, j] * Y[j]
        c = [mp.mpf(1)]
        if n > 1:
            c += list(mp.lu_solve(B[1:n, 1:n], -B[1:n, 0]))
        assert min(c) > 0
        s = [[mp.mpf(float(t)) for t in st[:, i]] for i in range(n)]
        s = [[t / sum(v) for t in v] for v in s]
        up = lo = mp.mpf(0)
        for i in range(n):
            x, y, u, v = s[i]
            X_, Y_, U, V = E[i]
            M, N = U + V, Y_ + U + V
            inc = x * sum(w[i, j] * s[j][1] for j in range(n))
            d = [m[i] * (1 - x) + b[i] * v - inc, inc - r[i] * y, g[i] * y - (a[i] + m[i]) * u, a[i] * u - (b[i] + m[i]) * v]
            h = [M / N, 1, Y_ * U / M, U] if old else [
                r[i] * M / (g[i] * N), 1, r[i] * b[i] * U * V / (g[i] ** 2 * M), r[i] * b[i] * V / (g[i] * a[i])]
            for hk, q, p, dk in zip(h, E[i], s[i], d):
                t = c[i] * hk * (1 - q / p) * dk
                up, lo = up + t, lo + abs(t)
        return float(up / lo)


def weights(X, Y, Z, g, m, D, old=False):
    M, N, r = Z.sum(0), Y + Z.sum(0), g + m
    if old:
        return M / N, np.ones_like(X), np.stack([Y * Z[0] / M, Z[0]])
    return r * M / (g * N), np.ones_like(X), np.stack([r * D[1] * Z[0] * Z[1] / (g**2 * M), r * D[1] * Z[1] / (g * D[0])])


def ratio(W, g, m, D, eq, c, wt, st):
    """V' divided by the sum of the absolute values of its terms. st: (..., 4, n) shares, x, y, z1, z2."""
    X, Y, Z = eq
    dx, dy, dz = rhs(W, g, m, D, st[..., 0, :], st[..., 1, :], st[..., 2:, :])
    t = np.stack([c * wt[0] * (1 - X / st[..., 0, :]) * dx, c * wt[1] * (1 - Y / st[..., 1, :]) * dy,
                  c * wt[2][0] * (1 - Z[0] / st[..., 2, :]) * dz[..., 0, :],
                  c * wt[2][1] * (1 - Z[1] / st[..., 3, :]) * dz[..., 1, :]])
    return t.sum((0, -1)) / np.abs(t).sum((0, -1))


def random_states(rng, eq, size):
    e = np.concatenate([[eq[0]], [eq[1]], eq[2]])
    sp = rng.choice([0.01, 0.3, 1, 3, 8], size)[:, None, None]
    st = np.where(rng.random((size, 1, 1)) < 0.7, e, 0.25) * np.exp(sp * rng.normal(size=(size,) + e.shape))
    low = rng.random(size) < 0.2
    st[low, 1] *= 10 ** rng.uniform(-12, -2, (low.sum(), 1))        # y close to zero everywhere
    k = rng.random(size) < 0.1
    st[k, rng.integers(0, 4), rng.integers(0, e.shape[1])] *= 1e-9   # one share close to zero
    return st / st.sum(1, keepdims=True)


def vdot(rng, nets, old=False):
    raw, bad, worst, cnt = 0, 0, -9.0, 0
    for _ in range(nets):
        W, g, m, D = network(rng, int(rng.integers(1, 9)))
        eq = equilibrium(W, g, m, D)
        c = cvec(eq[0], W, eq[1])
        assert c.min() > 0 and eq[1].min() > 0 and eq[0].min() > 0
        st = random_states(rng, eq, 3000)
        q = ratio(W, g, m, D, eq, c, weights(*eq, g, m, D, old), st)
        assert np.isfinite(q).all()
        cnt += len(q)
        v = q.max()
        if v > -1e-9:
            raw += v > 0
            v = precise(W, g, m, D, st[q.argmax()], old)
        worst, bad = max(worst, v), bad + (v > 0)
    print(f"vdot {'control, old weights' if old else 'weights of SATZ.md'}: V' > 0 in {bad} of {nets} networks ({raw} before "
          f"the check with 60 digits), {cnt} states, largest ratio {worst:.2e}", flush=True)


def climb(rng, n, starts, old=False, box=7):
    """Maximise the ratio over rates, network and state together, all logarithms in [-box, box]."""
    def unpack(p):
        p = np.clip(p, -box, box)
        W, g, m = np.exp(p[:n * n]).reshape(n, n), np.exp(p[n * n:n * n + n]), np.exp(p[n * n + n:n * n + 2 * n])
        D, t = np.exp(p[n * n + 2 * n:n * n + 4 * n]).reshape(2, n), p[n * n + 4 * n:-1].reshape(4, n)
        return W * (1 + np.exp(p[-1])) / rho(W, g + m), g, m, D, t

    def f(p):
        W, g, m, D, t = unpack(p)
        try:
            eq = equilibrium(W, g, m, D)
            c = cvec(eq[0], W, eq[1])
            if not (c.min() > 0 and eq[1].min() > 0 and eq[0].min() > 0):
                return 1.0
            st = np.concatenate([[eq[0]], [eq[1]], eq[2]]) * np.exp(t)
            v = ratio(W, g, m, D, eq, c, weights(*eq, g, m, D, old), (st / st.sum(0))[None])[0]
        except (np.linalg.LinAlgError, FloatingPointError):
            return 1.0
        return -v if np.isfinite(v) else 1.0
    best, bad, raw = -9.0, 0, 0
    for _ in range(starts):
        r = minimize(f, rng.normal(0, 1.5, n * n + 8 * n + 1), method="Powell", options=dict(maxfev=2500, xtol=1e-3, ftol=1e-7))
        W, g, m, D, t = unpack(r.x)
        eq = equilibrium(W, g, m, D)
        v = precise(W, g, m, D, np.concatenate([[eq[0]], [eq[1]], eq[2]]) * np.exp(t), old)
        best, bad, raw = max(best, v), bad + (v > 0), raw + (r.fun < 0)
    print(f"climb {'control, old weights' if old else 'weights of SATZ.md'}, {n} cities, box {box}: V' > 0 in {bad} of {starts} "
          f"climbs ({raw} before the check with 60 digits), largest ratio {best:.2e}", flush=True)


def spectrum(W, g, m, D):
    X, Y, Z = equilibrium(W, g, m, D)
    n, k = len(g), len(D)
    f = W @ Y
    J = np.zeros(((k + 1) * n,) * 2)
    J[:n] -= np.tile(np.diag(f), k + 1)
    J[:n, :n] += X[:, None] * W - np.diag(g + m)
    for i in range(k):
        J[(i + 1) * n:(i + 2) * n, i * n:(i + 1) * n] = np.diag(g if i == 0 else D[i - 1])
        J[(i + 1) * n:(i + 2) * n, (i + 1) * n:(i + 2) * n] = -np.diag(D[i] + m)
    return np.linalg.eigvals(J)


def eig(rng, n, stages, starts):
    def f(p):
        p = np.clip(p, -12, 12)
        W, g, m = np.exp(p[:n * n]).reshape(n, n), np.exp(p[n * n:n * n + n]), np.exp(p[n * n + n:n * n + 2 * n])
        D = np.exp(p[n * n + 2 * n:-1]).reshape(stages, n)
        try:
            e = spectrum(W * (1 + np.exp(p[-1])) / rho(W, g + m), g, m, D)
        except np.linalg.LinAlgError:
            return 1.0
        t = (e.real / np.abs(e)).max()
        return -t if np.isfinite(t) else 1.0
    best, bad = -9.0, 0
    for _ in range(starts):
        p = rng.normal(0, 1, n * n + (2 + stages) * n + 1)
        p[n * n:n * n + n] += 5
        p[n * n + n:n * n + 2 * n] -= 4
        p[-1] -= 2
        r = minimize(f, p, method="Powell", options=dict(maxfev=2500, xtol=1e-3, ftol=1e-8))
        best, bad = max(best, -r.fun), bad + (-r.fun > 1e-6)
    print(f"eig {stages} stages, {n} cities: unstable in {bad} of {starts} searches, largest Re/|lambda| {best:+.2e}", flush=True)


def run(W, g, m, D, st, T, logarithm=True):
    n, k = len(g), len(D)

    def plain(_, u):
        u = u.reshape(k + 2, n)
        dx, dy, dz = rhs(W, g, m, D, u[0], u[1], u[2:])
        return np.concatenate([dx, dy, dz.ravel()])

    def logs(_, u):                                     # log y keeps tiny infections accurate
        u = u.reshape(k + 2, n)
        y = np.exp(u[1])
        dx, _dy, dz = rhs(W, g, m, D, u[0], y, u[2:])
        return np.concatenate([dx, u[0] * (W @ y) / y - g - m, dz.ravel()])
    if not logarithm:
        return solve_ivp(plain, (0, T), st.ravel(), method="Radau", rtol=1e-9, atol=1e-12).y[:, -1].reshape(k + 2, n)
    t0 = 1 / (W.sum(1) + g + m + D.max(0)).min()
    s = solve_ivp(plain, (0, t0), st.ravel(), method="Radau", rtol=1e-9, atol=1e-25)
    u = s.y[:, -1].reshape(k + 2, n)
    assert s.status == 0 and u.min() > -1e-15 and u[:2].min() > 0
    u[1] = np.log(u[1])
    s = solve_ivp(logs, (t0, T + t0), u.ravel(), method="Radau", rtol=1e-8, atol=1e-10)
    e = s.y[:, -1].reshape(k + 2, n)
    e[1] = np.exp(e[1])
    return e if s.status == 0 else None


def sim(rng, count, case):
    for name, R in (("R0 > 1", None), ("R0 = 1", 1.0), ("R0 < 1", 0.9))[case:case + 1]:
        worst, fail, done = 0.0, 0, 0
        for i in range(count):
            n = int(rng.integers(1, 6))
            W, g, m, D = network(rng, n, R=R if R else 1 + 10 ** rng.uniform(-1, 1), spreads=(0.5, 1.0))
            rate = 1 / (g + m).min()
            target = np.zeros((4, n))
            if R is None:
                eq = equilibrium(W, g, m, D)
                target = np.concatenate([[eq[0]], [eq[1]], eq[2]])
                rate = 1 / -spectrum(W, g, m, D).real.max()
            else:
                target[0] = 1
                rate = max(1 / (g + m).min(), 1 / (D[1] + m).min(), 1 / (D[0] + m).min())
            st = np.zeros((4, n))                       # starts on the boundary: x = 0 in every city, one infected city
            mode = i % 4
            st[[3, 2, 3, 0][mode]] = 1
            j = rng.integers(n)
            st[:, j] = 0
            eps = [1e-8, 1.0, 1e-3, 1e-10][mode]
            st[1, j], st[3, j] = eps, 1 - eps
            T = (40 if R != 1.0 else 1e6) * rate
            e = run(W, g, m, D, st, T)
            if e is None:
                fail += 1
                continue
            done += 1
            worst = max(worst, np.abs(e - target).max())
        print(f"sim {name}: {done} trajectories from the boundary, {fail} solver failures, largest final distance {worst:.1e}", flush=True)


def reducible():
    """Control: one-way connection, infection only in the last city. Then W is not irreducible and the first city stays free."""
    W, g, m, D = np.array([[2.0, 0.0], [1.0, 2.0]]), np.ones(2), np.full(2, 0.1), np.full((2, 2), 0.5)
    e = run(W, g, m, D, np.array([[1, 0.9], [0, 0.1], [0, 0], [0, 0.0]]), 2000, logarithm=False)
    print(f"control, one-way connection: y at the end {e[1, 0]:.1e}, {e[1, 1]:.3f} (not irreducible, first city stays free)")


if __name__ == "__main__":
    part, seed = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = np.random.default_rng(23600 + seed)
    np.seterr(all="ignore")
    if part == "vdot":
        vdot(rng, 3000)
        vdot(rng, 600, old=True)
    elif part == "climb":
        climb(rng, 1, 6, old=True)
        for n, k in ((1, 25), (2, 12), (3, 6)):
            climb(rng, n, k)
    elif part == "wide":
        climb(rng, 1, 12, box=12)
    elif part == "eig":
        eig(rng, 1, 3, 8)
        for n, k in ((1, 20), (2, 12), (3, 6)):
            eig(rng, n, 2, k)
    else:
        if part == "sim0":
            reducible()
        sim(rng, 40, int(part[3]))

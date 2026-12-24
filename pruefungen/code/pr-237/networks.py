"""Reviewer's networks for theorem 1 (PR 237): eigenvalues at the equilibrium and long simulations.

Every city draws its own kind: two protected states with e < d, e > d, e = 0, or a mixture of three constant risks
(never increasing risk). Starts include cities without infection, cities with x = 0 and y(0) down to 1e-13.
Mode control: every city has three stages in a row, long immunity.
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve


def draw(rng, control, long):
    n = rng.integers(1, 5)
    g = 10 ** rng.uniform(-0.5, 0.5, n)
    A = np.zeros((n, 3, 3))  # z' = g y b + A z
    b = np.zeros((n, 3))
    out = np.zeros((n, 3))
    for i in range(n):
        scale = g[i] / 10 ** (rng.uniform(2.6, 3.2) if control else rng.uniform(0, 3.5 if long else 2))
        if control:
            d = np.full(3, 3 * scale)
            b[i, 0] = 1
            A[i] = np.diag(-d) + np.diag(d[:2], -1)
            out[i, 2] = d[2]
            continue
        kind = rng.integers(4)
        if kind == 3:
            b[i] = rng.dirichlet([1, 1, 1])
            out[i] = scale * 10 ** rng.uniform(0, 1.5, 3)
            A[i] = np.diag(-out[i])
        else:
            lo, hi = np.sort(scale * 10 ** rng.uniform(0, 1.5, 2))
            e, d = [(lo, hi), (hi, lo), (0, hi)][kind]
            c = scale * 10 ** rng.uniform(-0.5, 1.5)
            b[i, 0] = 1
            A[i, 0, 0], A[i, 1, 0], A[i, 1, 1], A[i, 2, 2] = -(c + e), c, -d, -1
            out[i, 0], out[i, 1] = e, d
    W = rng.random((n, n)) * (rng.random((n, n)) < 0.5) * 10 ** rng.uniform(-2, 0, (n, n))
    for i in range(n):
        W[i, (i + 1) % n] += 10 ** rng.uniform(-3, 0)
    R = np.abs(np.linalg.eigvals(W / g[:, None])).max()
    R0 = 1 + 10 ** (rng.uniform(-1.2, -0.5) if control else rng.uniform(-1.5, 1))
    return n, g, W * R0 / R, A, b, R0


def equilibrium(n, g, W, A, b):
    zi = np.array([-np.linalg.solve(A[i], b[i]) for i in range(n)])  # z = g y zi
    T = zi.sum(axis=1)
    y = 1 / (1 + g * T)
    for _ in range(3000):
        f = W @ y
        y = f / (g + f * (1 + g * T))
    y = np.exp(fsolve(lambda l: (1 - (1 + g * T) * np.exp(l)) * (W @ np.exp(l)) / (g * np.exp(l)) - 1, np.log(y), xtol=1e-13))
    return y, g[:, None] * y[:, None] * zi, T


def jacobian(n, g, W, A, b, y, z):
    x = 1 - y - z.sum(axis=1)
    f = W @ y
    J = np.zeros((4 * n, 4 * n))
    J[:n, :n] = x[:, None] * W - np.diag(g + f)
    for i in range(n):
        s = slice(n + 3 * i, n + 3 * i + 3)
        J[i, s] = -f[i]
        J[s, i] = g[i] * b[i]
        J[s, s] = A[i]
    return J


def main(mode, seed, n_eig, n_sim):
    rng = np.random.default_rng(seed)
    control = mode == "control"
    unstable, worst = 0, -np.inf
    for _ in range(n_eig):
        n, g, W, A, b, R0 = draw(rng, control, True)
        y, z, T = equilibrium(n, g, W, A, b)
        J = jacobian(n, g, W, A, b, y, z)
        lam = np.linalg.eigvals(J).real.max() * T.max()  # in units of the longest mean protection
        worst = max(worst, lam)
        unstable += lam > 1e-9
    print(f"{mode} seed {seed}: {n_eig} equilibria, unstable {unstable}, largest Re(lambda)*T {worst:.2e}")
    still = fail = 0
    far, low = 0, 0
    count = slow = 0
    while count < n_sim:
        n, g, W, A, b, R0 = draw(rng, control, False)
        ys, zs, T = equilibrium(n, g, W, A, b)
        J = jacobian(n, g, W, A, b, ys, zs)
        rate = -np.linalg.eigvals(J).real.max()
        if not control and rate * T.max() < 0.05:
            slow += 1  # would need too long a run
            continue
        count += 1
        l0 = np.log(10 ** rng.uniform(-13, -1, n))
        l0[(rng.random(n) < 0.3) & (np.arange(n) > 0)] = -np.inf  # no infection at the start
        z0 = rng.dirichlet([1, 1, 1, 1], n)[:, :3] * (1 - 1e-1)
        full = rng.random(n) < 0.3
        z0[full] /= z0[full].sum(axis=1)[:, None] / (1 - np.exp(l0[full]))[:, None]  # x(0) = 0
        two = (b[:, 0] == 1) & (not control)
        z0[two, 1] += z0[two, 2]
        z0[two, 2] = 0

        def rhs(t, s):
            y, z = np.exp(np.minimum(s[:n], 1)), s[n:].reshape(n, 3)
            x = 1 - y - z.sum(axis=1)
            m = s[:n].max()
            with np.errstate(over="ignore"):
                fy = (W * np.exp(np.minimum(s[None, :n] - s[:n, None], 600))).sum(axis=1)
            return np.concatenate([x * fy - g, (g[:, None] * y[:, None] * b + np.einsum("ijk,ik->ij", A, z)).ravel()])

        def plain(t, s):  # with y itself, for the first moments, where some cities have y = 0 or x = 0
            y, z = s[:n], s[n:].reshape(n, 3)
            return np.concatenate([(1 - y - z.sum(axis=1)) * (W @ y) - g * y,
                                   (g[:, None] * y[:, None] * b + np.einsum("ijk,ik->ij", A, z)).ravel()])

        s0 = np.concatenate([np.exp(l0), z0.ravel()])
        first = solve_ivp(plain, (0, 0.05 / g.max()), s0, method="RK45", rtol=1e-10, atol=0 * s0 + 1e-40)
        s0 = first.y[:, -1]
        s0[:n] = np.log(s0[:n])
        end = 40 * T.max() + 15 / rate + 40 / (g.min() * (R0 - 1)) if not control else 30 * T.max()
        sol = solve_ivp(rhs, (0, end), s0, method="LSODA", rtol=1e-7, atol=1e-9)
        if not sol.success:
            fail += 1
            continue
        tail = sol.y[:n, sol.t > 0.95 * end]
        d = np.abs(tail - np.log(ys)[:, None]).max()
        far = max(far, d)
        low = min(low, sol.y[:n, sol.t > T.min()].min())
        still += d < 1e-2
    print(f"{mode} seed {seed}: {n_sim} simulations, ended at y* {still}, solver failed {fail}, skipped as too slow {slow}, "
          f"largest |ln(y/y*)| at the end {far:.1e}, lowest y {np.exp(low):.0e}")


main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))

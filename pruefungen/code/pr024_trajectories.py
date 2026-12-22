"""Solutions from starts on the boundary: does V fall, do they reach the equilibrium? Floating point,
a hint only. Control: with c = 1 the same test must report a rise of V."""
import numpy as np
from scipy.integrate import solve_ivp

rng = np.random.default_rng(24)


def network():
    n = int(rng.integers(1, 6))
    ring = np.roll(np.eye(n), 1, axis=1)
    W = (np.maximum(ring, rng.random((n, n)) < rng.choice([0, .4]))) * 10 ** rng.uniform(-1.5, 1.5, (n, n))
    eq = rng.dirichlet([.7] * 3, n)
    eq = (eq + .003) / (eq + .003).sum(1, keepdims=True)
    x, y, z = eq.T
    g = x * (W @ y) / y
    return W, g, g * y / z, x, y, z


def weights(W, x, y):
    M = x[:, None] * W * y
    L = np.diag(M.sum(1)) - M
    n = len(x)
    c = np.linalg.lstsq(np.vstack([L.T, np.ones(n)]), np.r_[np.zeros(n), 1], rcond=None)[0]
    return c


def starts(n):
    e0 = np.eye(n)[0]
    yield "one city infected, others susceptible", 1e-6 * e0, 0 * e0
    yield "one city infected, others immune", 1e-6 * e0, 1 - e0
    yield "one city infected, everybody else immune", 1e-6 * e0, 1 - 1e-6 * e0
    yield "everybody infected", np.ones(n), np.zeros(n)
    p = rng.dirichlet([1] * 3, n)
    yield "random", p[:, 0], p[:, 1]


runs = far = failed = 0
rise = {"claimed c": 0, "c = 1": 0}
for _ in range(60):
    W, g, d, xs, ys, zs = network()
    n = len(g)

    def f(_, s):  # x is carried along: 1 - y - z would lose all digits where x is tiny
        x, y, z = s[:n], s[n:2 * n], s[2 * n:]
        new, rec, lost = x * (W @ y), g * y, d * z
        return np.r_[lost - new, new - rec, rec - lost]

    J = np.block([[xs[:, None] * W - np.diag(W @ ys + g), -np.diag(W @ ys)], [np.diag(g), -np.diag(d)]])
    slow = -np.linalg.eigvals(J).real.max()
    assert slow > 0
    c = weights(W, xs, ys)
    assert (c > 0).all()

    def V(s, c):
        x, y, z = s[:n, 1:], s[n:2 * n, 1:], s[2 * n:, 1:]
        G = lambda a, b: a - b[:, None] - b[:, None] * np.log(a / b[:, None])
        E = z * np.log(z / zs[:, None]) - z + zs[:, None]
        return (c[:, None] * (G(x, xs) + G(y, ys) + ys[:, None] * E)).sum(0)

    for name, y0, z0 in starts(n):
        T = 40 / slow + 40 / d.min()
        grid = np.r_[0, np.geomspace(1e-3 / (W.sum() + g.max() + d.max()), T, 1500)]
        r = solve_ivp(f, (0, T), np.r_[1 - y0 - z0, y0, z0], method="LSODA", t_eval=grid, rtol=1e-11, atol=1e-30)
        runs += 1
        if not r.success or (r.y[:, 1:] <= 0).any():
            failed += 1
            continue
        far += np.abs(r.y[:, -1] - np.r_[xs, ys, zs]).max() > 1e-6
        for key, w in (("claimed c", c), ("c = 1", np.ones(n) / n)):
            v = V(r.y, w)
            rise[key] += int((np.diff(v) > 1e-7 * (1 + v[:-1])).any())
print(f"{runs} runs, {failed} not evaluated, {far} end away from the equilibrium, V rises in: {rise}")

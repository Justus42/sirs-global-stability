"""Two cities (1 1; 1 1)-type mixing, three stages of rate 1: scan for pairs of stable closed cities that are unstable together."""
import numpy as np


def growth(W, g, d):
    """Largest real part at the endemic equilibrium of a network (floating point)."""
    n, m = d.shape
    k, f = 1 + g * (1 / d).sum(1), W.sum(1)
    for _ in range(200):                                # Newton from above on f = W y(f)
        y = f / (g + k * f)
        new = f - np.linalg.solve(np.eye(n) - W * (g / (g + k * f) ** 2), f - W @ y)
        done = np.max(abs(new / f - 1)) < 1e-13
        f = new
        if done:
            break
    y = f / (g + k * f)
    x = g * y / f
    J = np.zeros((n * (m + 1),) * 2)
    for i in range(n):
        r = i * (m + 1)
        J[r, ::m + 1] = x[i] * W[i]
        J[r, r] -= g[i]
        J[r, r:r + m + 1] -= f[i]
        for a in range(m):
            J[r + 1 + a, r + a] = g[i] if a == 0 else d[i, a - 1]
            J[r + 1 + a, r + 1 + a] = -d[i, a]
    return np.linalg.eigvals(J).real.max()


def closed(r0, g):
    return growth(np.array([[r0 * g]]), np.array([g]), np.ones((1, 3)))


if __name__ == "__main__":
    grid = 1 + np.logspace(-2.5, 0, 60)
    for g in (110.0, 133.0, 200.0, 300.0, 1000.0):
        ok = [r for r in grid if closed(r, g) < 0]
        hits = [(growth(g / 2 * np.array([[a, a], [b, b]]), np.full(2, g), np.ones((2, 3))), a, b)
                for a in ok for b in ok if a < b]
        bad = [h for h in hits if h[0] > 0]
        text = "largest growth %.4f at R0 = %.3f and %.3f" % max(bad) if bad else "-"
        print(f"gamma={g:g}: {len(bad)} of {len(hits)} pairs of stable closed cities are unstable together; {text}")

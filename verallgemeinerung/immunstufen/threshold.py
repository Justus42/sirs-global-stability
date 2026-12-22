"""Threshold Theta_m = min over equal stages of gamma*T, random check that unequal stages need more, R0 windows."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar


def theta(m):
    """gamma*T at which 1 + gamma Re P(i omega) first touches zero, m equal stages; a = arctan(omega/delta)."""
    fun = lambda a: np.log(m * np.tan(a)) - m * np.log(np.cos(a)) - np.log(-np.sin(m * a))
    hi = min(np.pi / 2, 2 * np.pi / m)
    r = minimize_scalar(fun, bounds=(np.pi / m + 1e-9, hi - 1e-9), method="bounded", options=dict(xatol=1e-12))
    return np.exp(r.fun), np.tan(r.x) ** 2


def theta_unequal(d, w):
    G = np.prod(d[:, None] / (1j * w + d[:, None]), axis=0)
    return (1 / d).sum() / -((1 - G) / (1j * w)).real.min()


def window(m, gT):
    """R0 interval on which the equilibrium is unstable, m equal stages of rate 1, gamma = gT/m."""
    g = gT / m
    def growth(r0):
        F = g * (r0 - 1) / (1 + g * m)
        J = np.diag(-np.ones(m + 1)) + np.diag(np.ones(m), -1)
        J[0, :] = -F
        J[1, 0] = g
        return np.linalg.eigvals(J).real.max()
    grid = 1 + np.logspace(-4, 3, 1500)
    s = np.array([growth(r) for r in grid])
    i = np.flatnonzero(s > 0)
    if len(i) == 0:
        return None
    return brentq(growth, grid[i[0] - 1], grid[i[0]]), brentq(growth, grid[i[-1]], grid[i[-1] + 1])


if __name__ == "__main__":
    rng, w = np.random.default_rng(3), np.logspace(-3, 3, 3001)
    for m in [3, 4, 5, 6, 8, 10, 20, 50]:
        line = "m=%d  Theta=%.4f  tan^2=%.4f" % (m, *theta(m))
        if m <= 6:
            line += "  smallest of 1500 unequal choices %.3f" % min(
                theta_unequal(np.exp(rng.normal(0, rng.choice([0.05, 0.5, 1.5]), m)), w) for _ in range(1500))
        print(line)
    x = np.linspace(3.2, 6.2, 2000001)
    print("fixed duration: Theta=%.6f" % (-1 / (np.sin(x) / x).min()))
    for m, gT in [(3, 330), (3, 400), (3, 1000), (3, 3000), (4, 100), (4, 400), (10, 20), (10, 100)]:
        print(f"m={m} gamma*T={gT}: unstable for R0 in", window(m, gT))

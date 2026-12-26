"""Limit of weak season and long immunity: eps g/w = K, R0 = 1 + rho w/g, g/w -> infinity:
u' = rho + K cos(om t) - x,  x' = exp(u) - x   (time in units of 1/w; a damped driven Toda oscillator).
Smallest K for which the periodic wave is unstable, over all rho and om.  The value ~0 at the edge
rho = 148 is the trivial limit
rho -> infinity, where all multipliers tend to modulus 1; melnikov.py treats it."""
import numpy as np
from numba import njit
from scipy.optimize import minimize


@njit(cache=True)
def pmap(u, x, rho, K, T, n):
    q = np.array([u, x, 1., 0., 0., 1.]); h = T / n; om = 2 * np.pi / T

    def f(q, t):
        e = np.exp(q[0])
        return np.array([rho + K * np.cos(om * t) - q[1], e - q[1], -q[4], -q[5],
                         e * q[2] - q[4], e * q[3] - q[5]])
    for k in range(n):
        t = k * h
        a = f(q, t); b = f(q + h / 2 * a, t + h / 2); c = f(q + h / 2 * b, t + h / 2)
        q = q + h / 6 * (a + 2 * b + 2 * c + f(q + h * c, t + h))
    return q


def F(y, K, n=300):
    rho, T = np.exp(np.clip(y, [-3, -2.5], [5, 2.5]))
    u, x = np.log(rho), rho
    for k in np.linspace(0, K, max(6, int(4 * K)))[1:]:
        for _ in range(15):
            q = pmap(u, x, rho, k, T, n)
            A = np.array([[q[2] - 1, q[3]], [q[4], q[5] - 1]])
            d = np.linalg.solve(A, [u - q[0], x - q[1]])
            u += d[0]; x += d[1]
            if not np.isfinite(u) or abs(d[0]) > 5:
                return 5.
            if abs(d).sum() < 1e-10:
                break
        else:
            return 5.
    return 1 + q[2] + q[5] + q[2] * q[5] - q[3] * q[4]


if __name__ == "__main__":
    G = [(a, b) for a in np.linspace(-2, 5, 12) for b in np.linspace(-2.5, 2.5, 14)]
    for K in (2.6, 2.8, 2.9, 2.95, 2.96, 2.97, 2.98, 3.0, 3.1):
        S = sorted((F(np.array(g), K), g) for g in G)[:3]
        m = min((minimize(F, g, args=(K,), method="Nelder-Mead") for _, g in S), key=lambda r: r.fun)
        print(f"K={K}: smallest 1+tr+det = {m.fun:.4f} (fine {F(m.x, K, 2000):.4f}) at rho, T = {np.exp(np.clip(m.x, [-3, -2.5], [5, 2.5])).round(3)}", flush=True)

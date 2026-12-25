"""Numerical cross-check for pull request 271, floating point, a hint and no proof.

Integrates the equations for the shares s, i, r (rates copied from the table in BEWEIS.md) for a given
pressure J, computes the pressure that the infected then exert, and looks for J that reproduce themselves.
R0 from (3.21) by integrating i' = suscept - gamma * i, which is the limit J -> 0. Uses nothing of the author's code.
"""
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq

# from, to, susceptibility, gamma, delta
RANGES = [(0, 20, 1, 10, 0), (20, 21, 2000, 0, 0), (21, 22, 1, 0, 10), (22, 24, 1, 10, 0), (24, 27, 1, 10, 0)]


def weight(a):  # infectivity 200/(3B) times population B (27 - a)/3
    return 200 / 3 * (27 - a) / 3


def exerted(J, loss=True, linear=False):
    """Pressure exerted; for linear=True the infected per unit of pressure with everybody susceptible."""
    y = np.array([1.0, 0.0, 0.0, 0.0])  # s, i, r, accumulated pressure
    low = 0.0
    for a0, a1, k, g, d in RANGES:
        d = d if loss else 0

        def f(a, y):
            s, i, r, _ = y
            new = k if linear else k * J * s
            ds = 0 if linear else -new + d * r
            return [ds, new - g * i, 0 if linear else g * i - d * r, weight(a) * i if a0 >= 24 else 0]

        sol = solve_ivp(f, (a0, a1), y, method="LSODA", rtol=1e-11, atol=1e-14)
        y = sol.y[:, -1]
        low = min(low, sol.y[:3].min())
    if not linear:
        assert low > -1e-9 and abs(y[:3].sum() - 1) < 1e-8
    return y[3]


def roots(loss):
    grid = np.geomspace(1e-7, 60, 160)
    v = np.array([exerted(J, loss) - J for J in grid])
    return [brentq(lambda J: exerted(J, loss) - J, grid[k], grid[k + 1], xtol=1e-13)
            for k in range(len(grid) - 1) if v[k] * v[k + 1] < 0]


print("net reproduction 2/51 * (24 + int_24^27 (27-a)/3):", 2 / 51 * (24 + quad(lambda a: (27 - a) / 3, 24, 27)[0]))
print("R0 - 10 =", exerted(0, linear=True) - 10)
print("exerted - J at 1/10000, 1/400, 1/5, 8:", [float("%.3g" % (exerted(J) - J)) for J in (1e-4, 1 / 400, 0.2, 8)])
print("self-reproducing J:", roots(True))
print("control, immunity for life:", roots(False))

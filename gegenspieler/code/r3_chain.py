"""Round 3, part D: every step of stufe4/zeitmittel/SATZ.md on simulated solutions.

Finite windows [t1, t1+T], boundary terms included, so nothing has to have settled:
 (1)  gamma_i + D(ln y_i)/T - sum_j W_ij G_i g_j/g_i >= 0
 (2)  <z_i/x_i> G_i - <z_i> - boundary = (gamma/kappa) <H_i> >= 0   (identity and sign)
Control: k immune stages with a sustained cycle. There (1) must still hold, and the
analogue of (2), G <z_k/x> >= <z_k> for the last stage z_k, must fail in some city.
"""
import sys

import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, "../../numerik")
from model import equilibrium, sample_parameters


def solve(W, gamma, delta, u0, z0, T, k=1):
    n = len(gamma)

    def f(t, s):
        u, z = s[:n], s[n:].reshape(k, n)
        y = np.exp(u)
        du = (1 - y - z.sum(0)) * (W * np.exp(np.minimum(u - u[:, None], 500))).sum(1) - gamma
        inflow = np.vstack([gamma * y, k * delta * z[:-1]])
        return np.r_[du, (inflow - k * delta * z).ravel()]
    return solve_ivp(f, (0, T), np.r_[u0, np.tile(z0 / k, k)], method="LSODA", rtol=1e-10, atol=1e-13, dense_output=True)


def averages(sol, a, b, n, k, m=400001):
    t = np.linspace(a, b, m)
    s = np.hstack([sol.sol(c) for c in np.array_split(t, 20)])
    u, stages = s[:n], s[n:].reshape(k, n, -1)
    y, z = np.exp(u), stages.sum(0)
    mean = lambda v: ((v[:, 1:] + v[:, :-1]) / 2).mean(1)
    return u, y, z, stages[-1], 1 - y - z, mean


def main():
    rng = np.random.default_rng(11)
    low1 = low2 = low_h = np.inf
    ident, cases = 0.0, 0
    for c in range(60):
        n = 1 + c % 5
        W, gamma, delta = sample_parameters(rng, n, ("moderate", "wide", "slow")[c % 3], ("full", "cycle", "sparse")[c % 4 % 3])
        q = rng.dirichlet(np.ones(3), n)
        slow = 1 / delta.min()
        sol = solve(W, gamma, delta, np.log(q[:, 0]), q[:, 1], 3 * slow)
        if not sol.success:
            continue
        a, T = 0.02 * slow, 2 * slow  # window starts inside the transient
        u, y, z, _, x, mean = averages(sol, a, a + T, n, 1)
        if min(x.min(), z.min()) <= 0:
            continue
        cases += 1
        G, g = np.exp(mean(np.log(x))), np.exp(mean(u))
        low1 = min(low1, ((gamma + (u[:, -1] - u[:, 0]) / T - G * (W @ g) / g) / gamma).min())
        kap = gamma + delta
        w = 1 - (kap / gamma)[:, None] * z
        H = (1 - w) * (G[:, None] / x - 1) + (1 - G)[:, None] * (np.log(x / G[:, None]) - (w - G[:, None]) * (x - w) / (1 - w))
        F = -w - (1 - G)[:, None] * np.log(1 - w)
        left = G * mean(z / x) - mean(z) - gamma / kap ** 2 * (1 - G) * (F[:, -1] - F[:, 0]) / T
        right = gamma / kap * mean(H)
        ident = max(ident, (abs(left - right) / mean(z)).max())
        low2 = min(low2, (left / mean(z)).min())
        low_h = min(low_h, H.min())
    print("SIRS networks: %d cases; lowest (1) %.3g, lowest (2) %.3g, lowest H %.3g, identity error in (2) %.1e" % (cases, low1, low2, low_h, ident))
    for name, W, gamma, delta, k in (
            ("1 city, 20 stages", [[3.0]], [1.0], [0.1], 20),
            ("1 city,  1 stage ", [[3.0]], [1.0], [0.1], 1),
            ("2 cities, 20 stages", [[2.5, .4], [.6, 2.6]], [1.0, 1.05], [0.1, 0.1], 20)):
        W, gamma, delta = map(np.array, (W, gamma, delta))
        n = len(gamma)
        xs, ys, zs = equilibrium(W, gamma, delta)
        sol = solve(W, gamma, delta, np.log(ys) + .3, zs, 6000, k)
        u, y, z, last, x, mean = averages(sol, 4000, 6000, n, k)
        G, g = np.exp(mean(np.log(x))), np.exp(mean(u))
        one = (gamma - G * (W @ g) / g) / gamma
        two = (G * mean(last / x) - mean(last)) / mean(last)
        print(name, "| swing of ln y %.2f" % np.ptp(u[0]), "| (1)", one.round(4), "| (2)", two.round(4))


main()

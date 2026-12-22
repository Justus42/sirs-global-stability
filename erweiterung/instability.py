"""Search for a locally unstable endemic equilibrium (would refute convergence): maximise the largest
real part of the Jacobian's eigenvalues, relative to its spectral radius, by differential evolution.

Usage: python instability.py {seirs|sairs|stages20} cities seed
stages20 is the positive control: one city, 20 immune stages, must give a positive value.
"""
import sys
import numpy as np
from scipy.optimize import differential_evolution
from model import equilibrium


def jac(P, eq):
    x, a, y, z = eq
    n = len(x)
    f = P["WA"] @ a + P["WI"] @ y
    I, d = np.eye(n), np.diag
    # variables a, y, z with x = 1-a-y-z
    return np.block([[x[:, None] * P["WA"] - d(f + P["al"] + P["kap"] + P["mu"]), x[:, None] * P["WI"] - d(f), -d(f)],
                     [d(P["al"]), -d(P["ga"] + P["mu"]), 0 * I], [d(P["kap"]), d(P["ga"]), -d(P["de"] + P["mu"])]])


def value(v, model, n):
    if model == "stages20":
        W, de = np.exp(v[0]), np.exp(v[1])
        k = 20
        y = (1 - 1 / W) / (1 + k / de)
        if W <= 1:
            return 1.0
        J = np.zeros((k + 1, k + 1))
        J[0] = -W * y
        J[0, 0] += 0.0
        J[1, 0] = 1
        for i in range(1, k + 1):
            J[i, i] = -de
            if i > 1:
                J[i, i - 1] = de
    else:
        r = np.exp(v)
        P = dict(al=r[:n], ga=r[n:2 * n], de=r[2 * n:3 * n], mu=0 * r[:n], WI=r[3 * n:3 * n + n * n].reshape(n, n))
        t = r[3 * n + n * n:]
        P["kap"], P["WA"] = (0 * r[:n], 0 * P["WI"]) if model == "seirs" else (t[:n], t[n:].reshape(n, n))
        eq = equilibrium(P)
        if eq is None or min(e.min() for e in eq) < 1e-10:
            return 1.0
        J = jac(P, eq)
    ev = np.linalg.eigvals(J)
    osc = ev[np.abs(ev.imag) > 1e-9 * np.abs(ev).max()]       # real eigenvalues tend to 0 at the threshold, trivial
    return 1.0 if len(osc) == 0 else -(osc.real / np.abs(osc)).max()


if __name__ == "__main__":
    model, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    dim = 2 if model == "stages20" else 3 * n + n * n + (0 if model == "seirs" else n + n * n)
    r = differential_evolution(value, [(-5, 5)] * dim, args=(model, n), seed=seed, popsize=6, maxiter=60 if n > 1 else 150,
                               tol=0, polish=False)
    print(f"{model}, {n} cities, seed {seed}: largest Re/|.| of an oscillating eigenvalue = {-r.fun:.4g}")

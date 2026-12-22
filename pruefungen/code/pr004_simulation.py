"""Review of PR 4, point 5: own simulation of a sample of the networks without weights.

Different integrator and coordinates than the PR: implicit Radau in (ln y, ln z)
with analytic Jacobian; converged = within 1e-4 of the equilibrium at the end AND
over the last 10 % of the time. Usage: python pr004_simulation.py PATH_TO_numerik CASES"""
import json
import random
import sys
from collections import Counter
from multiprocessing import Pool

import numpy as np
from scipy.integrate import solve_ivp

from sirs_exact import equilibrium_float


def job(a):
    n, dist, r, seed = a
    W, g, d = (np.array(r[k]) for k in ("W", "gamma", "delta"))
    ys = equilibrium_float(W, g, d)
    zs, xs = g * ys / d, d * 0 + 1 - ys * (1 + g / d)
    J = np.block([[xs[:, None] * W - np.diag(g + W @ ys), -np.diag(W @ ys)], [np.diag(g), -np.diag(d)]])
    sigma = np.linalg.eigvals(J).real.max()

    def f(t, s):
        u, v = s[:n], s[n:]
        q = W * np.exp(u - u[:, None])
        return np.r_[(1 - np.exp(u) - np.exp(v)) * q.sum(1) - g, g * np.exp(u - v) - d]

    def jac(t, s):
        u, v = s[:n], s[n:]
        q = W * np.exp(u - u[:, None])
        x = 1 - np.exp(u) - np.exp(v)
        e = g * np.exp(u - v)
        return np.block([[x[:, None] * q - np.diag(x * q.sum(1) + np.exp(u) * q.sum(1)),
                          -np.diag(np.exp(v) * q.sum(1))], [np.diag(e), -np.diag(e)]])

    rng, out = np.random.default_rng(seed), []
    for kind in ("one city", "random", "immune"):
        if kind == "one city":
            y, z = np.full(n, 1e-9), np.full(n, 1e-6)
            y[rng.integers(n)] = 1e-2
        elif kind == "random":
            p = rng.dirichlet(np.ones(3), n)
            y, z = p[:, 0], p[:, 1]
        else:
            z = 1 - 10 ** rng.uniform(-2, -1, n)
            y = (1 - z) * 10 ** rng.uniform(-6, -1, n)
        T = 40 / abs(sigma)
        with np.errstate(all="ignore"):
            s = solve_ivp(f, (0, T), np.log(np.r_[y, z]), method="Radau", jac=jac, rtol=1e-7,
                          atol=1e-8, t_eval=np.linspace(0.9 * T, T, 50))
        if not s.success:
            out.append("solver failure")
            continue
        err = np.abs(s.y - np.log(np.r_[ys, zs])[:, None]).max()
        out.append("converged" if err < 1e-4 and sigma < 0 else f"not converged {err:.1e}")
    return n, dist, r["k"], out


if __name__ == "__main__":
    pool = []
    for n in (2, 3, 4):
        for dist in ("moderate", "wide", "slow", "extreme"):
            with open(f"{sys.argv[1]}/results/p4_n{n}_{dist}.json") as f:
                pool += [(n, dist, r) for r in json.load(f)["not_feasible"] if r["status"] == "infeasible"]
    pick = random.Random(5).sample(pool, int(sys.argv[2]))
    with Pool(4) as p:
        res = p.map(job, [(*q, i) for i, q in enumerate(pick)], chunksize=1)
    print(dict(Counter(o.split()[0] + (" " + o.split()[1] if " " in o else "") for r in res for o in r[3])))
    print([r for r in res if any(o != "converged" for o in r[3])])

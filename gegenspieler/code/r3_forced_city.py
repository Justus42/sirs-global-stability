"""Round 3, part B: attack the one-city inequality in the time domain.

One city driven by an ARBITRARY periodic force of infection f(t) >= 0:
    x' = delta z - x f,   y' = x f - gamma y,   z' = gamma y - delta z.
Claim: margin = log(<z/x> exp<log x> / <z>) >= 0 for every periodic solution.
Differential evolution minimises margin / var(log x) over pulse trains, period and rates.
Control: with k = 8 immune stages (z = sum of stages) the argument breaks, and
the same search must find a negative margin there.
Pulses are instantaneous (x -> x e^-a), between pulses the flow is linear, so
the periodic solution is computed exactly by matrix exponentials (no ODE solver).
"""
import os
import sys
from multiprocessing import Pool

os.environ["OPENBLAS_NUM_THREADS"] = "1"  # matrices are tiny, threads only collide
import numpy as np
from scipy.linalg import expm
from scipy.optimize import differential_evolution

NODES, WEIGHTS = np.polynomial.legendre.leggauss(12)


def margin(par, k, pulses, panels=6):
    delta = np.exp(par[0])  # gamma = 1
    gaps, a = np.exp(par[1:1 + pulses]), np.exp(par[1 + pulses:])
    m = k + 1  # state: y, z_1..z_k ; x = 1 - sum
    A = np.zeros((m, m))
    A[0, 0] = -1
    for j in range(1, m):
        A[j, j] = -k * delta
        A[j, j - 1] = 1 if j == 1 else k * delta
    # pulse: y += (1-e^-a) x
    M, c, kicks = np.eye(m), np.zeros(m), []
    flows = [expm(A * g) for g in gaps]
    for q, F in zip(a, flows):
        P = np.eye(m)
        P[0] -= -np.expm1(-q)
        kick = np.zeros(m)
        kick[0] = -np.expm1(-q)
        kicks.append((P, kick))
        M, c = F @ P @ M, F @ (P @ c + kick)
    s = np.linalg.solve(np.eye(m) - M, c)
    tot = lx = lx2 = zx = zm = 0.0
    for (P, kick), F, g in zip(kicks, flows, gaps):
        s = P @ s + kick
        # panels graded towards the pulse
        e = g * np.r_[0, np.logspace(-4, 0, panels)]
        for lo, hi in zip(e[:-1], e[1:]):
            t = (lo + hi) / 2 + (hi - lo) / 2 * NODES
            v = np.array([expm(A * u) @ s for u in t])
            z, x = v[:, 1:].sum(1), 1 - v.sum(1)
            w = WEIGHTS * (hi - lo) / 2
            tot += w.sum(); lx += w @ np.log(x); lx2 += w @ np.log(x) ** 2
            zx += w @ (z / x); zm += w @ z
        s = F @ s
    lx /= tot
    var = lx2 / tot - lx ** 2
    return np.log(zx / zm) + lx, var


def objective(par, k, pulses):
    v, var = margin(par, k, pulses)
    return v / (var + 1e-9)


def job(args):
    k, pulses, seed = args
    bounds = [(-7, 2)] + [(-4, 6)] * pulses + [(-5, 3)] * pulses
    r = differential_evolution(objective, bounds, args=(k, pulses), seed=seed, maxiter=40,
                               popsize=8, tol=1e-8, polish=False)
    v, var = margin(r.x, k, pulses)
    return k, pulses, seed, r.fun, v, var, np.exp(r.x).round(4).tolist()


if __name__ == "__main__":
    jobs = [(k, p, s) for k in (8, 1) for p in (1, 2, 3) for s in (1, 2)]
    with Pool(4) as pool:
        for r in pool.imap(job, jobs, chunksize=1):
            print("stages %d, pulses %d, seed %d: min margin/var = %.4f (margin %.3g, var %.3g) delta,gaps,a = %s" % r, flush=True)

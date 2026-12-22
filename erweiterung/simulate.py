"""Simulate random networks and measure the distance to the endemic equilibrium at the end (LSODA).

Usage: python simulate.py {seirs|outside|stages20} seed count.  outside = SAIRS networks violating the condition of part C.
stages20 is the positive control (one city, W = 3, 20 immune stages, waning 0.1): it must keep oscillating.
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from model import random_network, equilibrium, weights, rhs

model, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = np.random.default_rng(seed)
if model == "stages20":
    k, W, de = 20, 3.0, 0.1 * 20                             # mean immune time 10
    def f(t, v):
        y, z = v[0], v[1:]
        d = -de * z
        d[1:] += de * z[:-1]
        d[0] += y
        return np.r_[W * (1 - v.sum()) * y - y, d]
    s = solve_ivp(f, (0, 3000), np.r_[.01, np.zeros(k)], method="LSODA", rtol=1e-9, atol=1e-12, t_eval=np.linspace(2500, 3000, 4000))
    print(f"control stages20: y between {s.y[0].min():.4g} and {s.y[0].max():.4g} after t = 2500")
    sys.exit()
worst, done, slow = 0, 0, 0
while done < count:
    P = random_network(rng, "seirs" if model == "seirs" else "sairs", spread=1.5)
    eq = equilibrium(P)
    if eq is None or min(e.min() for e in eq) < 1e-6:
        continue
    k, q = weights(P, eq)[5], weights(P, eq)[3]
    th = k / (eq[1] + eq[2])
    if model == "outside" and ((th >= 0) & (th <= q)).all():
        continue
    n = len(eq[0])
    a0 = np.zeros(n)
    a0[0] = 1e-3
    v0 = np.r_[a0, np.zeros(2 * n)]

    def f(t, v):
        a, y, z = v.reshape(3, n)
        return np.concatenate(rhs(P, 1 - a - y - z, a, y, z)[1:])
    target = np.r_[eq[1], eq[2], eq[3]]
    T, v, d = 200.0, v0, 1.0
    for _ in range(12):                                       # extend the time until the orbit has settled
        s = solve_ivp(f, (0, T), v, method="LSODA", rtol=1e-9, atol=1e-13)
        v = s.y[:, -1]
        d = np.abs(v / target - 1).max()
        if d < 1e-5:
            break
        T *= 2
    done += 1
    slow += d >= 1e-5
    worst = max(worst, d)
print(f"{model} seed {seed}: {done} networks, {slow} not within 1e-5 of the equilibrium, largest relative distance {worst:.2g}")

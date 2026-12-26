"""Simulation of the examples (floating point, a hint only): where do different starts end?"""
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import solve_ivp

from certificate import convert, field, guesses, jacobian
from examples import EXAMPLES

fig, axes = plt.subplots(1, 3, figsize=(13, 4), layout="constrained")
for ax, make in zip(axes, EXAMPLES):
    ex = make()
    n, fx, N = ex["n"], convert(ex, float), np.array([float(v) for v in ex["N"]])
    eq = [np.array(z) for z in guesses(ex)]
    print(ex["name"])
    for t in (0, .2, .4, .6, .8, 1):
        z0 = (1 - t) * eq[0] + t * eq[2]
        z0[n:] *= 1.3                                      # 30 % more infectives than on the segment
        sol = solve_ivp(lambda _, z: field(fx, list(z)), (0, 1500), z0, method="LSODA", rtol=1e-9, atol=1e-14,
                        jac=lambda _, z: np.array(jacobian(fx, list(z))), t_eval=np.linspace(0, 1500, 6001))
        z = sol.y[:, -1]
        dist = [float(np.abs(z[n:] / e[n:] - 1).max()) for e in eq]
        k = int(np.argmin(dist))
        print(f"  start {t:.1f}: ends at equilibrium {k + 1}, relative distance {dist[k]:.1e}")
        share = sol.y[n + 1] * N[1] / (N @ sol.y[n:])
        ax.plot(sol.t, 100 * share, color=["#2a78d6", "#888888", "#eb6834"][k], lw=1.3)
    for e, ls in zip(eq, ("-", ":", "-")):
        ax.axhline(100 * e[n + 1] * N[1] / (N @ e[n:]), color="black", lw=.7, ls=ls, alpha=.6)
    ax.set(title=f"Beispiel {ex['name'][-1]}", xlabel="Jahre", xlim=(0, 400), ylim=(0, 100))
axes[0].set_ylabel("Anteil der Gruppe 2 an allen Infizierten (%)")
fig.savefig(sys.argv[1] if len(sys.argv) > 1 else "results/verlaeufe.png", dpi=160)

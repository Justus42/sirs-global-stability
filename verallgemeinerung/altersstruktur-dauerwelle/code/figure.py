"""Picture for BERICHT.md (floating point). Usage: python3 figure.py out.png   (needs scipy, matplotlib)"""
import json
import sys

import matplotlib
import numpy as np
from scipy.integrate import solve_ivp

import flow

matplotlib.use("Agg")
import matplotlib.pyplot as plt

M = flow.example1()
a, b, c, k, g, e = (np.array([float(x) for x in v]) for v in M.q[:6])
m = np.array([[float(x) for x in r] for r in M.q[6]])
t = json.load(open("tube1.json"))
E, IDX = np.array([1, 1, 1, 0, 0, 0.0]), (0, 1, 3, 4)


def f(_, z):
    I = np.exp(z[3:])
    mix = m @ I
    return np.concatenate([a + b * np.roll(z[:3], 1) - (c + mix) * z[:3], (k * mix * z[:3] + g * np.roll(I, 1)) / I - e])


def start(u):
    z = np.zeros(6)
    for q, i in zip(t["c"], IDX):
        z[i] = np.polyval(q[::-1], u)
    z[2] = 1 + (u - sum(t["l"][i] * (z[i] - E[i]) for i in IDX)) / t["l"][2]
    return z


T = 40
tt = np.linspace(0, T, 40001)
i3 = float(M.eq[5]) * 100
fig, ax = plt.subplots(1, 2, figsize=(11, 3.9), sharey=True, layout="constrained", width_ratios=(1.5, 1))
for u, col, lab in ((2.0, "#d95f02", "großer Start (u = 2)"), (0.25, "#1f77b4", "kleiner Start (u = 0,25)")):
    y = i3 * np.exp(solve_ivp(f, (0, T), start(u), t_eval=tt, method="LSODA", rtol=1e-10, atol=1e-12).y[5])
    # envelope: maximum and minimum of each upswing
    hi = np.where((y[1:-1] > y[:-2]) & (y[1:-1] >= y[2:]))[0] + 1
    lo = np.where((y[1:-1] < y[:-2]) & (y[1:-1] <= y[2:]))[0] + 1
    ax[0].plot(tt[hi], y[hi], color=col, lw=2, label=lab)
    ax[0].plot(tt[lo], y[lo], color=col, lw=2)
    w = tt >= T - 1
    ax[1].plot(tt[w], y[w], color=col, lw=2 if u < 1 else 4, alpha=1 if u < 1 else .5)
for x in ax:
    x.axhline(i3, color="black", ls="--", lw=1)
    x.set_xlabel("Zeit (Einheit: mittlere Lebensdauer)")
    x.spines[["top", "right"]].set_visible(False)
ax[0].text(T, i3 + .02, "Gleichgewicht", ha="right", va="bottom", fontsize=9)
ax[0].set_ylim(0)
ax[0].set_ylabel("Infizierte in Gruppe 3 (%)")
ax[0].set_title("Höchster und tiefster Stand je Welle")
ax[1].set_title("Am Ende: beide auf derselben Welle")
ax[0].legend(frameon=False, fontsize=9, loc="upper right")
fig.savefig(sys.argv[1], dpi=160)

#!/usr/bin/env python3
"""Draws figure.svg for the plain-language text. Illustration only, no part of the proof.

Left and middle: three cities in a one-way ring, five starts. Right: a single city whose immunity
lasts equally long on average, but passes through one stage or through many.
Needs numpy, scipy, matplotlib. Usage: python figure.py [output file]
"""
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import solve_ivp

TOL = dict(method="LSODA", rtol=1e-10, atol=1e-13)

# --- three cities -------------------------------------------------------------------------------
W = np.array([[0.0, 2.0, 0.0], [0.0, 0.0, 4.0], [6.0, 0.0, 0.0]])
GAMMA = np.array([1.0, 2.0, 3.0])
DELTA = np.array([0.1, 0.1, 0.1])


def field(_, s):
    y, z = s[:3], s[3:]
    infections = (1 - y - z) * (W @ y)
    return np.concatenate([infections - GAMMA * y, GAMMA * y - DELTA * z])


def equilibrium():
    y = np.full(3, 0.1)
    for _ in range(10_000):  # the monotone iteration of Gatti and Como, Theorem 1
        force = W @ y / GAMMA
        y = force / (1 + (1 + GAMMA / DELTA) * force)
    return 1 - y - GAMMA * y / DELTA, y, GAMMA * y / DELTA


def balancing_weights(x_eq, y_eq):
    """c > 0 such that the matrix c_i x*_i W_ij y*_j has equal row and column sums."""
    a = x_eq[:, None] * W * y_eq[None, :]
    lhs = np.diag(a.sum(axis=1)) - a.T
    c = np.linalg.svd(lhs)[2][-1]
    return np.abs(c) / np.abs(c).max()


def lyapunov(s, eq, c):
    y, z = s[:3].T, s[3:].T
    x = 1 - y - z
    xe, ye, ze = eq
    return (c * (x - xe - xe * np.log(x / xe) + y - ye - ye * np.log(y / ye)
                 + ye * (z - ze - ze * np.log(z / ze)))).sum(axis=1)


STARTS = [  # y and z of the three cities
    [0.001, 0, 0, 0.001, 0.001, 0.001],
    [0, 0.3, 0, 0.001, 0.001, 0.001],
    [0.6, 0.6, 0.6, 0.1, 0.1, 0.1],
    [0.01, 0.01, 0.01, 0.9, 0.9, 0.9],
    [0.05, 0, 0.4, 0.5, 0.8, 0.0],
]


# --- one city, immunity in `stages` steps ---------------------------------------------------------
def staged(stages, r0=3.0, immunity=20.0, end=400.0):
    """Infected fraction; mean infectious time 1, mean immune time `immunity`."""
    rate = stages / immunity

    def rhs(_, s):
        y, z = s[0], s[1:]
        return np.concatenate([[r0 * (1 - y - z.sum()) * y - y, y - rate * z[0]],
                               rate * (z[:-1] - z[1:])])

    t = np.linspace(0, end, 8001)
    sol = solve_ivp(rhs, (0, end), [0.01] + [0.0] * stages, t_eval=t, **TOL)
    return t, sol.y[0]


def draw():
    eq = equilibrium()
    assert np.abs(field(0, np.concatenate([eq[1], eq[2]]))).max() < 1e-12
    c = balancing_weights(eq[0], eq[1])
    plt.rcParams.update({"font.size": 8, "axes.titlesize": 9, "axes.labelsize": 8.5,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "axes.titlelocation": "left", "svg.fonttype": "path",
                         "svg.hashsalt": "sirs", "font.family": "DejaVu Sans"})
    fig, (a, b, d) = plt.subplots(1, 3, figsize=(7.2, 2.6), width_ratios=[1, 1, 1.15],
                                  layout="constrained")
    colors = ["#0072B2", "#D55E00", "#009E73", "#CC79A7", "#7A5C00"]
    styles = ["-", (0, (5, 1.5)), (0, (1.5, 1)), "-.", (0, (3, 1, 1, 1, 1, 1))]
    t = np.linspace(0, 60, 3001)
    for start, col, ls in zip(STARTS, colors, styles):
        s = solve_ivp(field, (0, 60), start, t_eval=t, **TOL).y
        a.plot(t, 100 * s[0], color=col, ls=ls, lw=1.2)
        v = lyapunov(s[:, 1:], eq, c)
        shown = v > 1e-7  # below that, rounding errors dominate
        assert (np.diff(v[shown]) < 0).all(), "V must decrease"
        b.semilogy(t[1:][shown], v[shown], color=col, ls=ls, lw=1.2)
    a.axhline(100 * eq[1][0], color="black", lw=0.8, zorder=0)
    a.annotate("equilibrium", (60, 100 * eq[1][0]), (60, 13), ha="right",
               arrowprops=dict(arrowstyle="-", lw=0.6))
    a.set(title="Five starts, one end", xlabel="time", ylabel="infected in city 1 (%)")
    b.set(title="$V$ falls along each of them", xlabel="time", ylabel="$V$ (log scale)", xlim=(0, 60))

    for stages, col, ls, lw in ((1, "#0072B2", "-", 1.6), (20, "#D55E00", (0, (4, 1.2)), 1.2)):
        ts, y = staged(stages)
        d.plot(ts, 100 * y, color=col, ls=ls, lw=lw, label=f"{stages} stage" + "s" * (stages > 1))
        late = y[ts > 300]
        print(f"{stages} stages: infected fraction for t > 300 between {late.min():.5f} and {late.max():.5f}")
    d.set(title="Many stages: waves return", xlabel="time", ylabel="infected (%)", xlim=(0, 200), ylim=(-1, 48))
    d.legend(title="one city, immunity lost in", frameon=False, loc="upper right", ncols=2, title_fontsize=8)
    return fig


if __name__ == "__main__":
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("figure.svg")
    draw().savefig(out, dpi=200, metadata={"Date": None} if out.suffix == ".svg" else None)

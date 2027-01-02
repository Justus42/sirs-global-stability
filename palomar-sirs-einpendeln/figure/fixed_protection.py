"""Figure for EXPLAINER.md: the same infection with two kinds of protection, and the variation of the time of protection.

Panel a is a floating-point calculation, not a proof. The unit of time is the infectious period, drawn as 10 days.
Everybody is infectious for one unit at the constant rate R. The wave is the exact one for phi = pi / 3 in
verallgemeinerung/feste-schutzdauer-lean/BEWEIS.md, protection of fixed length r = 2.314 and R = 3.371. The other curve has
the same past infections and the same mean infectivity, but the protection of the ordinary SIRS model, two random stages of
mean r / 2. Time 0 is a maximum of the susceptible fraction in the wave.

Panel b shows what the theorems in lean/ChallengeWaningSIRS.lean say.

Usage: python3 fixed_protection.py [OUTPUT.png]
"""
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ellipj, ellipk, ellipkinc

PHI, UNIT, STEP, END = np.pi / 3, 10, 1 / 2000, 25.0  # radians, days, units, units
WAVE, SETTLE, GREY = "#c2571a", "#1b6ca8", "#4a4a4a"


def alpha_beta(m):
    beta = ellipkinc(PHI, m)
    s, c = np.sin(PHI), np.cos(PHI)
    return beta * (1 - m * s**4) / (2 * s * c * np.sqrt(1 - m * s**2)), beta


def defect(m):
    a, b = alpha_beta(m)
    return a - a**2 + b * quad(lambda x: m * np.sin(x)**2 / np.sqrt(1 - m * np.sin(x)**2), 0, PHI)[0]


M = brentq(defect, 0.4, 0.8, xtol=1e-14)
ALPHA, BETA = alpha_beta(M)
PERIOD = 2 * ellipk(M) / BETA


def profile(t):
    x, y = (ellipj(BETA * (np.asarray(t) + d), M)[0] for d in (-0.5, 0.5))
    return ALPHA - BETA * M * np.sin(PHI) * x * y


def infections(t):  # times R
    return profile(t) * profile(np.asarray(t) - 1)


R = quad(infections, 0, PERIOD, epsabs=1e-12)[0]
r = PERIOD - 1


def simulate(shift):
    """Susceptible fraction with the protection of the ordinary SIRS model after the past of the wave."""
    n, steps, rate = round(1 / STEP), round(END / STEP), 2 / r
    ages = np.arange(STEP / 2, r, STEP)
    past = infections(shift - ages) / R
    y = STEP * np.sum(np.exp(-rate * ages) * past)
    z = STEP * np.sum(rate * ages * np.exp(-rate * ages) * past)
    new = np.empty(n + steps)
    new[:n] = past[:n][::-1]
    window, s = new[:n].sum(), np.empty(steps)
    for k in range(steps):
        s[k] = 1 - y - z
        new[n + k] = s[k] * R * STEP * window
        window += new[n + k] - new[k]
        y, z = y + STEP * (new[n + k] - rate * y), z + STEP * (rate * y - rate * z)
    return s


def main(path):
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 300})
    grid = np.linspace(0, PERIOD, 20001)
    shift = grid[np.argmax(profile(grid))]
    t = np.arange(round(END / STEP)) * STEP
    wave, other = 100 * profile(shift + t) / R, 100 * simulate(shift)
    print(f"r = {r:.4f}, R0 = {R:.4f}, period {PERIOD:.4f}; wave {wave.min():.1f} to {wave.max():.1f} percent, "
          f"equilibrium {100 / R:.1f}; other curve starts at {other[0]:.1f}, ends at {other[-1]:.2f}")
    fig, (left, right) = plt.subplots(1, 2, figsize=(9, 4), width_ratios=[1.25, 1], layout="constrained")
    left.axhline(100 / R, color="#8a8a8a", lw=0.8, zorder=0)
    left.plot(UNIT * t, wave, color=WAVE, lw=1.7)
    left.plot(UNIT * t, other, color=SETTLE, lw=1.7, ls=(0, (5, 1.5)))
    left.text(250, 45, "protected for exactly the same time", color="#a04512", ha="right")
    left.text(250, 13, "random time as in the ordinary SIRS model", color=SETTLE, ha="right")
    left.set(xlim=(0, 250), ylim=(0, 60), xlabel="days", ylabel="susceptible people (%)")
    left.set_title("a  The same past infections, $R_0$ and mean\n    time of protection", loc="left", fontsize=11)

    rows = [("Same time\nfor everybody", 0, 0, WAVE, "examples with waves"),
            ("Any distribution", 0, 48.34, WAVE, "waves for a constructed\ncourse, $R_0$ near 1"),
            ("Gamma\ndistribution", 0, 100 / np.sqrt(2), WAVE, "waves for a constructed\ncourse, $R_0$ near 1"),
            ("Gamma\ndistribution", 100 / np.sqrt(2), 140, SETTLE, "always settles"),
            ("Ordinary\nSIRS model", 100 / np.sqrt(2), 100, SETTLE, "always settles")]
    levels = [0, 1, 2, 2, 3]  # the gamma distributions share a line
    for k, (_, a, b, colour, text) in zip(levels, rows):
        if a == b:
            right.plot([a], [-k], "o", color=colour, ms=9, clip_on=False, zorder=3)
        else:
            right.barh(-k, b - a, left=a, height=0.34, color=colour, hatch=None if colour == WAVE else "///",
                       edgecolor="white", lw=0)
        right.text(4 if a == b else a + 1, -k if a == b else -k + 0.22, text, color=GREY,
                   va="center" if a == b else "bottom", ha="left", fontsize=9)
    right.set_yticks([0, -1, -2, -3], [rows[k][0] for k in (0, 1, 2, 4)])
    right.tick_params(axis="y", length=0, pad=9)
    right.set_xticks([0, 25, 48.34, 70.71, 100], ["0", "25", "48", "71", "100"])
    right.set(xlim=(0, 140), ylim=(-3.5, 0.7), xlabel="standard deviation of the time of protection\n(% of its mean)")
    right.set_title("b  What is proved, by how much the time\n    of protection varies between people", loc="left", fontsize=11)
    fig.savefig(path)
    return fig


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parent / "fixed-protection.png")

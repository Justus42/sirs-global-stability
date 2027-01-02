"""Figure for EXPLAINER.md: three courses of infectivity, the same R0, the same level in the end.

The curves are floating-point simulations of the model for one population in lean/ChallengeWaningSIRS.lean,
not proofs. Closed population (m = 0), c = 1/10 and d = 1/365 per day, R0 = 3.

At the start 1 in 1000 people has just been infected, everybody else is susceptible.

Usage: python3 three_courses.py [OUTPUT.png]
"""
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

C, D, R0, START = 1 / 10, 1 / 365, 3.0, 1e-3
STEP, YEARS, MEMORY = 0.1, 8, 150  # days, years, days

ages = (np.arange(int(MEMORY / STEP)) + 0.5) * STEP


def bump(first, last):
    """Infectivity between two days after the infection, zero outside."""
    x = np.clip((ages - first) / (last - first), 0, 1)
    return np.sin(np.pi * x) ** 2


# Name, course of infectivity, colour, dashes. Each is bounded by a multiple of the probability of being still protected.
COURSES = [
    ("from day 0, fading", np.exp(-C * ages), "#1b6ca8", "-"),
    ("days 3 to 10", bump(3, 10), "#c2571a", (0, (5, 1.5))),
    ("days 14 to 28", bump(14, 28), "#5b4b8a", (0, (1.2, 1.2))),
]


def simulate(shape):
    """New infections per day as a fraction of the population."""
    lam = R0 * shape / (shape.sum() * STEP)
    steps = int(YEARS * 365 / STEP)
    new = np.zeros(steps)
    y, z = START, 0.0
    for k in range(steps):
        past = new[max(0, k - len(lam)):k][::-1]
        force = STEP * (lam[:len(past)] @ past) + (START * lam[k] if k < len(lam) else 0.0)
        new[k] = (1 - y - z) * force
        y, z = y + STEP * (new[k] - C * y), z + STEP * (C * y - D * z)
    return lam, new


def main(path):
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False,
                         "legend.frameon": False, "figure.dpi": 100, "savefig.dpi": 300})
    level = (1 - 1 / R0) / (1 / C + 1 / D)
    fig, (left, right) = plt.subplots(1, 2, figsize=(9, 3.9), width_ratios=[1, 1.9], layout="constrained")
    for name, shape, colour, dashes in COURSES:
        lam, new = simulate(shape)
        years = (np.arange(len(new)) + 0.5) * STEP / 365
        tail = new[years > YEARS - 1]
        print(f"{name}: peak {1000 * new.max():.1f}, last year between {1000 * tail.min():.3f} and "
              f"{1000 * tail.max():.3f}, level {1000 * level:.3f} new infections per 1000 people and day")
        left.plot(ages, lam, color=colour, ls=dashes, lw=1.8, label=name)
        right.plot(years, 1000 * new, color=colour, ls=dashes, lw=1.6)
    left.set(xlim=(0, 40), ylim=(0, None), xlabel="days since the infection", ylabel="infectivity of a person (per day)")
    left.set_title("a  Three courses of infectivity,\n    all with $R_0$ = 3", loc="left", fontsize=11)
    left.legend(title="infectious", alignment="left")
    right.axhline(1000 * level, color="#6b6b6b", lw=0.9, zorder=0)
    right.annotate(f"common level: {1000 * level:.2f}", (YEARS, 1000 * level), (0, 12), textcoords="offset points",
                   ha="right", color="#4a4a4a")
    right.annotate("first waves cut off:\nthey reach up to 49", (0.72, 5.5), color="#4a4a4a", va="center", ha="left",
                   xytext=(1.95, 5.5))
    right.set(xlim=(0, YEARS), ylim=(0, 6), xlabel="years since the start", ylabel="new infections per 1000 people and day")
    right.set_title("b  After the first waves all three\n    settle at the same level", loc="left", fontsize=11)
    fig.savefig(path)
    return fig


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parent / "three-courses.png")

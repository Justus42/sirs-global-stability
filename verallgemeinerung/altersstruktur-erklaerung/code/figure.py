"""Figure for the explanation: two equal populations that end at different levels of infection.

The rates are those of `levelRates` in lean/SIRS/AgeStructure/LevelsStatement.lean, including the susceptibility
1/10^8 and the death rate 1/(70 - a) from age 44 on.  Both populations start without immunity.  They differ only
in the share that is infected at time 0, which is the same at every age.

This is a floating-point simulation, not a proof.  The program also reports from when on the level stays in the
window of the Lean theorem `two_levels` ([1/50, 1/20] or [3, 5]) for one life span of 70 years.

Usage: python3 figure.py > ../results/figure.txt      (writes ../zwei-bevoelkerungen.png)
"""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq

OUT = Path(__file__).resolve().parent.parent
YEARS = 250
FEW, MANY = 0.01, 0.20
BLUE, ORANGE = "#1f6fb4", "#c2611a"
WINDOW = {"low": (1 / 50, 1 / 20), "high": (3.0, 5.0)}


class Model:
    """Ages 0-70 in cells of 1/n year.  Each cohort moves one cell per step, the level is frozen during a step."""

    def __init__(self, n):
        self.h = 1 / n
        a = self.age = (np.arange(70 * n) + 0.5) / n
        self.b = np.select([a < 20, a < 21, a < 22, a < 24, a < 44], [1 / 20, 1e-8, 400, 1e-8, 1 / 20], 1e-8)
        g = np.where(((a >= 20) & (a < 21)) | ((a >= 23) & (a < 24)), 8.0, 0.0)
        w = np.where((a >= 22) & (a < 23), 8.0, 0.0)
        self.pop = np.where(a < 44, 1.0, (70 - a) / 26)     # people of age a per newborn
        self.weight = np.where((a >= 22) & (a < 23), 1 / 40, np.where(a >= 44, 4 / 13 * self.pop, 0.0))
        self.recover, self.wane = -np.expm1(-g * self.h), -np.expm1(-w * self.h)

    def level(self, X):
        return float(self.weight @ X[1]) * self.h

    def share(self, X):
        return float(self.pop @ X[1] / self.pop.sum())

    def step(self, X, J):
        s, i, r = X
        p = -np.expm1(-self.b * J * self.h)
        Y = np.array([s * (1 - p) + r * self.wane, i * (1 - self.recover) + s * p, r * (1 - self.wane) + i * self.recover])
        Z = np.empty_like(Y)
        Z[:, 1:], Z[:, 0] = Y[:, :-1], (1, 0, 0)
        return Z

    def run(self, infected, years):
        X = np.zeros((3, len(self.age)))
        X[0], X[1] = 1 - infected, infected
        out = []
        for m in range(round(years / self.h) + 1):
            J = self.level(X)
            out.append((m * self.h, J, self.share(X)))
            X = self.step(X, J)
        return np.array(out)

    def equilibrium(self, J):
        X = np.zeros((3, len(self.age)))
        X[0] = 1
        for _ in range(len(self.age) + 1):
            X = self.step(X, J)
        return X


def level_map(J):
    """The level that results from the constant level J (formula (1) of ../altersstruktur-zwei-niveaus/BEWEIS.md)."""
    e, u, v = np.exp(-8), np.exp(-J), np.exp(-400 * J)
    P = e * (1 - u) + u * (1 - v)
    S = u * v + (1 - e) ** 2 * (1 - u)
    return P / 40 + 4 * (e * P + S * (1 - u))


def entry(run, window):
    """First time from which on the level stays in the window until the end of the run."""
    outside = np.flatnonzero((run[:, 1] < window[0]) | (run[:, 1] > window[1]))
    return run[outside[-1] + 1, 0]


def main():
    J = {k: brentq(lambda x: level_map(x) - x, *WINDOW[k]) for k in WINDOW}
    for n in (20, 40, 80):
        m = Model(n)
        eq = {k: m.equilibrium(J[k]) for k in J}
        runs = {"low": m.run(FEW, 600), "high": m.run(MANY, 600)}
        print(f"cells of 1/{n} year")
        for k in J:
            r, t0 = runs[k], entry(runs[k], WINDOW[k])
            print(f"  {k:4s} equilibrium: level {J[k]:.6f}, infected {100 * m.share(eq[k]):.2f} %")
            print(f"       start with {100 * r[0, 2]:.0f} % infected: level in the window from year {t0:.1f}, "
                  f"for 70 years at year {t0 + 70:.1f}")
            print("       infected in %: " + ", ".join(f"year {t}: {100 * r[t * n, 2]:.1f}" for t in (0, 50, 100, 250, 600)))
            assert abs(r[-1, 1] - J[k]) < 1e-3
    plot(m, eq, runs)


def plot(m, eq, runs):
    plt.rcParams.update({"font.size": 11, "axes.titlesize": 11, "axes.labelsize": 11, "xtick.labelsize": 9,
                         "ytick.labelsize": 9, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.titlelocation": "left"})
    fig, (a, b) = plt.subplots(1, 2, figsize=(10.5, 4.5), layout="constrained", gridspec_kw={"width_ratios": [1.15, 1]})
    for k, col, start in (("high", ORANGE, "Start: 20 von 100 infiziert"), ("low", BLUE, "Start: 1 von 100 infiziert")):
        r = runs[k]
        t1 = entry(r, WINDOW[k]) + 70
        now = r[:, 0] <= YEARS
        a.plot(r[now, 0], 100 * r[now, 2], color=col, lw=2.2)
        a.plot(t1, 100 * np.interp(t1, r[:, 0], r[:, 2]), "o", ms=8, mfc="white", mec=col, mew=2, zorder=3)
        a.text(52 if k == "high" else 8, 40 if k == "high" else 11.5, start, color=col)
        end = 100 * m.share(eq[k])
        a.text(YEARS, end + 3, f"läuft auf {end:.0f} von 100 zu", color=col, ha="right")
        b.plot(m.age, 100 * eq[k][1], color=col, lw=2.2, ls="-" if k == "high" else (0, (4, 1.2)))
    a.plot([], [], "o", ms=8, mfc="white", mec="0.35", mew=2, label="ab hier greift der Lean-Satz, falls die Rechnung stimmt")
    a.legend(frameon=False, loc="upper left", fontsize=9, borderaxespad=0)
    a.set(xlim=(0, YEARS + 4), ylim=(-1, 100), xlabel="Jahre", ylabel="Infizierte in der Bevölkerung (%)")
    a.set_title("a  Gleiche Raten, anderer Anfang:\n    zwei verschiedene Niveaus")
    b.set(xlim=(0, 70), ylim=(-1, 104), xlabel="Alter (Jahre)", ylabel="Infizierte in diesem Alter (%)")
    b.set_title("b  Wer auf den beiden Niveaus\n    infiziert ist")
    b.text(47, 88, "hohes Niveau", color=ORANGE)
    b.text(47, 4, "niedriges Niveau", color=BLUE)
    fig.supxlabel("Künstliche Raten, keine echte Krankheit. Alle Kurven sind Computerrechnungen.", fontsize=9, color="0.35")
    fig.savefig(OUT / "zwei-bevoelkerungen.png", dpi=200)


if __name__ == "__main__":
    main()

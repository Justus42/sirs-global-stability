"""Figure for BERICHT.md: waves with and without vaccination, and the approach to the new equilibrium by duration of vaccine protection."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from model import sirs
Y = 365.25
R0, D, IMM = 8.2, 7., 3.2 * Y
BLUE, ORANGE, GREY = "#1F5FA8", "#C25A00", "#6B6B6B"


def make():
    plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8,
                         "axes.spines.top": False, "axes.spines.right": False, "axes.titlelocation": "left"})
    fig, (a, b) = plt.subplots(1, 2, figsize=(7.2, 3.3), layout="constrained")
    for q, c, ls, txt, at in ((0, BLUE, "-", "ohne Impfung", (3.15, 1.15)), (.5, ORANGE, "--", "mit Impfung", (3.15, .06))):
        s = sirs(R0, D, IMM, q * (R0 - 1) / IMM)
        r = s.run(6 * Y)
        a.plot(r.t / Y, 100 * (np.exp(r.y[0]) + np.exp(r.y[1])), color=c, ls=ls, lw=1.6)
        a.text(*at, txt, color=c)
    a.set(yscale="log", ylim=(5e-6, 150), xlim=(-.1, 6), xlabel="Jahre seit Beginn", ylabel="gerade infiziert (%, log. Skala)",
          title="Impfen: niedriger, seltener, nicht schneller ruhig")
    a.set_yticks([1e-4, 1e-2, 1, 100], ["0,0001", "0,01", "1", "100"])
    a.grid(axis="y", color="#E3E3E3", lw=.6)
    s0 = sirs(R0, D, IMM)
    calm = [np.log(s0.eq[0]), np.log(s0.eq[1]), s0.eq[2], 0.]
    for fac, c, ls, txt, at in ((5, "#7A2E00", ":", "5-mal so lang", (12, 1.62)), (1, "#222222", "-", "gleich lang", (3, 1.1)), (.5, BLUE, "-.", "halb so lang", (3.3, .68))):
        s = sirs(R0, D, IMM, .5 * (R0 - 1) / (IMM * fac), IMM * fac)
        r = s.run(25 * Y, start=calm)
        rel = (np.exp(r.y[0]) + np.exp(r.y[1])) / (s.eq[0] + s.eq[1])
        b.plot(r.t / Y, rel, color=c, ls=ls, lw=1.6)
        b.text(*at, txt, color=c)
        print("figure, right: x%.1f start %.3f min %.3f max %.3f, after 10 years %.3f" % (fac, rel[0], rel.min(), rel.max(), rel[np.searchsorted(r.t, 10 * Y)]))
    b.set(xlim=(-.3, 25), ylim=(0, None), xlabel="Jahre seit Impfbeginn", ylabel="infiziert (1 = neues Gleichgewicht)",
          title="Je nach Dauer des Impfschutzes")
    b.grid(axis="y", color="#E3E3E3", lw=.6)
    return fig


if __name__ == "__main__":
    make().savefig("results/wellen-tempo.png", dpi=200)

"""Figure for BERICHT.md: waves with and without vaccination, and tempo against vaccination by duration of vaccine protection."""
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
    for q, c, ls, txt, at in ((0, BLUE, "-", "ohne Impfung", (3.15, 1.15)), (.5, ORANGE, "--", "mit Impfung", (3.15, .115))):
        s = sirs(R0, D, IMM, q * (R0 - 1) / IMM)
        r = s.run(6 * Y)
        a.plot(r.t / Y, 100 * (np.exp(r.y[0]) + np.exp(r.y[1])), color=c, ls=ls, lw=1.6)
        a.text(*at, txt, color=c)
    a.set(yscale="log", ylim=(5e-6, 150), xlim=(-.1, 6), xlabel="Jahre seit Beginn", ylabel="gerade infiziert (%, log. Skala)",
          title="Impfen: niedriger, seltener, nicht schneller ruhig")
    a.set_yticks([1e-4, 1e-2, 1, 100], ["0,0001", "0,01", "1", "100"])
    a.grid(axis="y", color="#E3E3E3", lw=.6)
    q = np.linspace(0, .8, 41)
    for fac, c, ls, txt in ((5, "#7A2E00", ":", "5-mal so lang"), (2, ORANGE, "--", "2-mal so lang"), (1, "#222222", "-", "gleich lang"), (.5, BLUE, "-.", "halb so lang")):
        h = []
        for v in q:
            e = sirs(R0, D, IMM, v * (R0 - 1) / (IMM * fac), IMM * fac).eig()
            h.append(np.log(2) / -e[np.abs(e.imag) > 0].real.max())
        b.plot(100 * q, h, color=c, ls=ls, lw=1.8)
        b.text(82, h[-1], txt, color=c, va="center")
    b.set(xlim=(0, 112), ylim=(0, 480), xlabel="Impfrate (% der Rate, die ausrottet)", ylabel="Tage, bis Schwankungen sich halbieren",
          title="Tempo je nach Dauer des Impfschutzes")
    b.set_xticks([0, 20, 40, 60, 80])
    b.grid(axis="y", color="#E3E3E3", lw=.6)
    return fig


if __name__ == "__main__":
    make().savefig("results/wellen-tempo.png", dpi=200)

"""Figure for BERICHT.md (German labels)."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from model import cv_max
from starts import run, outbreak, rhs

def draw(path):
    plt.rcParams.update({"font.size": 11, "axes.labelsize": 10, "xtick.labelsize": 9, "ytick.labelsize": 9,
                         "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 300})
    fig, (a, b) = plt.subplots(2, 1, figsize=(6.4, 6.6), layout="constrained")
    # (a) largest spread with an unstable equilibrium; says nothing about waves next to a stable equilibrium
    R = np.r_[np.geomspace(1.03, 1.5, 22), np.linspace(1.6, 8.5, 28)]
    for G, c, st, lab in ((380, "#0072B2", "-", "380-mal so lang"), (52, "#B34700", "--", "52-mal so lang"), (20, "#555555", ":", "20-mal so lang")):
        a.plot(R, [100 * cv_max(r, G) for r in R], st, color=c, lw=2, label=lab)
    a.axhline(100, color="#999999", lw=1)
    a.text(8.5, 97, "gleichmäßiges Nachlassen (exponentiell)", ha="right", va="top", fontsize=9, color="#555555")
    a.set(xscale="log", xlim=(1, 9), ylim=(0, 106), xlabel="Ansteckungen je Fall ohne Immunität (R0)",
          ylabel="Streuung der Schutzdauer\n(% des Mittelwerts)")
    a.set_xticks([1, 1.5, 2, 3, 5, 8], ["1", "1,5", "2", "3", "5", "8"]); a.minorticks_off()
    a.set_title("Ohne Impfung: instabiles Gleichgewicht nur unter den Linien", loc="left", fontsize=11)
    a.legend(title="Schutz im Mittel … wie die Ansteckung", title_fontsize=9, fontsize=9, frameon=False, loc="upper right", bbox_to_anchor=(1, .9))
    # (b) long after the same outbreak, with and without vaccination: R0 = 3, mean 52, 16 stages, infectious 7 days
    R0, G, m = 3, 52, 16; yr = 365 / 7; t = np.linspace(0, 8 * yr, 6000)
    for p, c, lw in ((0, "#555555", 2), (1 / 43, "#B34700", 1.6)):
        u = run(R0, G, m, p, outbreak(m))[5]
        q = solve_ivp(rhs, (0, t[-1]), u, method="LSODA", rtol=1e-9, atol=1e-12, args=(R0, m / G, p), t_eval=t)
        v = 100 * np.exp(q.y[0])
        b.plot(t / yr, v, color=c, lw=lw)
        print("p", p, "mean", v.mean(), "peak", v.max(), "trough", v.min())
    b.set(xlim=(0, 8), ylim=(0, 4), xlabel="Jahre (Ausschnitt lange nach dem Ausbruch)", ylabel="gerade ansteckend (%)")
    b.text(.1, 3.75, "ohne Impfung: ruhig", color="#555555", fontsize=9, va="center")
    b.text(2.2, 3.75, "mit Impfung: 40 Dosen je 100 Personen und Jahr", color="#B34700", fontsize=9, va="center")
    b.yaxis.set_major_formatter(lambda v, _: f"{v:.0f}")
    b.set_yticks(range(5))
    b.set_title("Rechenbeispiel: Impfen schaltet Wellen ein (R0 = 3, Streuung 25 %)", loc="left", fontsize=11)
    fig.savefig(path)
    return fig

if __name__ == "__main__":
    draw(Path(__file__).parent / "results" / "wellen.png")

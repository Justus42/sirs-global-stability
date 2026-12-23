"""Figure for BERICHT.md (German labels)."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from model import cv_max
from simulate import rhs, eq

def draw(path):
    plt.rcParams.update({"font.size": 11, "axes.labelsize": 10, "xtick.labelsize": 9, "ytick.labelsize": 9,
                         "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 300})
    fig, (a, b) = plt.subplots(2, 1, figsize=(6.4, 6.6), layout="constrained")
    # (a) largest spread that allows waves
    R = np.r_[np.geomspace(1.03, 1.5, 22), np.linspace(1.6, 8.5, 28)]
    for G, c, st, lab in ((380, "#0072B2", "-", "380-mal so lang"), (52, "#B34700", "--", "52-mal so lang"), (20, "#555555", ":", "20-mal so lang")):
        a.plot(R, [100 * cv_max(r, G) for r in R], st, color=c, lw=2, label=lab)
    a.axhline(100, color="#999999", lw=1)
    a.text(8.5, 97, "gleichmäßiges Nachlassen (exponentiell)", ha="right", va="top", fontsize=9, color="#555555")
    a.set(xscale="log", xlim=(1, 9), ylim=(0, 106), xlabel="Ansteckungen je Fall ohne Immunität (R0)",
          ylabel="Streuung der Schutzdauer\n(% des Mittelwerts)")
    a.set_xticks([1, 1.5, 2, 3, 5, 8], ["1", "1,5", "2", "3", "5", "8"]); a.minorticks_off()
    a.set_title("Dauerwellen gibt es nur unterhalb der Linien", loc="left", fontsize=11)
    a.legend(title="Schutz im Mittel … wie die Ansteckung", title_fontsize=9, fontsize=9, frameon=False, loc="upper right", bbox_to_anchor=(1, .9))
    # (b) infected share over time, R0 = 2, T = 1 year, infectious 7 days, CV = 1/3
    R0, G, m = 2.0, 52, 9; yr = 365 / 7
    y0 = eq(R0, G, m, 0.0); y0[0] += .5 * y0[1]; y0[1] *= .5
    p = .3 * (R0 - 1) / G
    s1 = solve_ivp(rhs, (0, 40 * yr), y0, method="LSODA", rtol=1e-9, atol=1e-13, args=(R0, G, m, 0.0))
    t = np.linspace(0, 6 * yr, 1500)
    s1 = solve_ivp(rhs, (0, t[-1]), s1.y[:, -1], method="LSODA", rtol=1e-9, atol=1e-13, args=(R0, G, m, 0.0), t_eval=t)
    t2 = np.linspace(0, 24 * yr, 9000)
    s2 = solve_ivp(rhs, (0, t2[-1]), s1.y[:, -1], method="LSODA", rtol=1e-9, atol=1e-13, args=(R0, G, m, p), t_eval=t2)
    b.plot(t / yr - 6, 100 * s1.y[1], color="#555555", lw=2); b.plot(t2 / yr, 100 * s2.y[1], color="#B34700", lw=1.6)
    b.axvline(0, color="#999999", lw=1)
    top = 100 * s2.y[1].max()
    b.set(xlim=(-6, 24), ylim=(0, top * 1.22), xlabel="Jahre seit Beginn der Impfung", ylabel="gerade ansteckend (%)")
    b.text(-5.7, top * 1.13, "ohne Impfung", color="#555555", fontsize=9, va="center")
    b.text(.4, top * 1.13, "mit Impfung: 15 Dosen je 100 Personen und Jahr", color="#B34700", fontsize=9, va="center")
    b.yaxis.set_major_formatter(lambda v, _: f"{v:.1f}".replace(".", ","))
    b.set_title("Mittleres Impftempo kann Wellen auslösen (Rechenbeispiel, R0 = 2)", loc="left", fontsize=11)
    fig.savefig(path)
    n = len(t2) // 2
    print("mean before", 100 * s1.y[1].mean(), "mean after (last 12 y)", 100 * s2.y[1][n:].mean(), "peak", 100 * s2.y[1][n:].max())
    return fig

if __name__ == "__main__":
    draw(Path(__file__).parent / "results" / "wellen.png")

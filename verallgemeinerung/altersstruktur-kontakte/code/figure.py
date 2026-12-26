"""Figure for the report: growth rate of the leading oscillation in every scanned case."""
import glob
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

NAMES = {"rsv-seirs": "RSV, voller Schutz\nfür rund ein halbes Jahr", "rsv-partial": "RSV, lebenslanger\nTeilschutz",
         "pertussis": "Keuchhusten,\nnachlassender Schutz", "pertussis-boost": "Keuchhusten,\nSchutz wird aufgefrischt",
         "box": "Weit gefasste Spannen,\nkeine bestimmte Krankheit"}
INK, MUTED, BLUE, RED = "#191919", "#666666", "#257de0", "#ec4647"
rng = np.random.default_rng(0)
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9, "text.color": INK, "axes.labelcolor": MUTED,
                     "xtick.color": MUTED, "ytick.color": INK})
fig, ax = plt.subplots(figsize=(7.2, 4.4), layout="constrained")
for i, s in enumerate(NAMES):
    v = [dict(c.split("=") for c in l.rstrip().split("\t")[4:]) for f in glob.glob(f"results/scan/{s}-[0-9].tsv") for l in open(f)]
    x = np.array([float(d["re"]) for d in v if d["im"] != "nan"])
    ax.scatter(x, i + rng.uniform(-.24, .24, len(x)), s=7, color=BLUE, alpha=.35, linewidths=0)
known = [("M10", .0597465738), ("M5", .0505098685), ("M2", .250087248)]     # code/control.py
k = len(NAMES)
ax.scatter([z for _, z in known], [k] * 3, s=46, marker="D", color=RED, edgecolors="white", linewidths=1)
ax.annotate("M10 und M5", (.06, k), (0, 9), textcoords="offset points", ha="center", color=MUTED, fontsize=8)
ax.annotate("M2", (.25, k), (0, 9), textcoords="offset points", ha="center", color=MUTED, fontsize=8)
ax.axvline(0, color=INK, lw=1)
ax.set_xscale("symlog", linthresh=.01, linscale=.5)
ax.set_xlim(-10, 1)
ax.set_xticks([-10, -1, -.1, -.01, 0, .01, .1, 1], ["−10", "−1", "−0,1", "−0,01", "0", "0,01", "0,1", "1"])
ax.minorticks_off()
ax.set_yticks(range(k + 1), [*NAMES.values(), "Zum Vergleich: konstruierte\nBeispiele (PR 278)"])
ax.set_ylim(k + .6, -.6)
ax.set_xlabel("Wachstumsrate der am schwächsten gedämpften gefundenen Schwingung, pro Jahr\n"
              "links der Linie: Schwingung klingt ab, rechts: Gleichgewicht ist instabil")
ax.grid(axis="x", color="#e6e6e6", lw=.6)
ax.set_axisbelow(True)
ax.spines[["top", "right", "left"]].set_visible(False)
ax.tick_params(length=0)
fig.savefig("../daempfung.png", dpi=200)

"""Figure: the same new infections from two immunity durations, both with an annually repeating beta."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

z = np.load("results/twin.npz")
t = z["t"]
fig, ax = plt.subplots(1, 2, figsize=(11, 4))
ax[0].plot(t, z["B1"] * z["S1"] * z["I"] * 100 / 52, color="#333333", lw=2)
ax[0].set_ylabel("Neuinfektionen, % der Bevölkerung pro Woche")
ax[0].set_title("Diese eine Kurve entsteht aus beiden")
for b, c, l in (("B1", "#1f6fb4", "Immunität im Mittel 1 Jahr"), ("B2", "#d1661b", "Immunität im Mittel 6 Monate")):
    ax[1].plot(t, z[b] / (365 / 7), color=c, lw=2, label=l)
ax[1].set_ylabel("Ansteckungsrate β(t), geteilt durch Genesungsrate")
ax[1].set_title("Dazu passende Ansteckungsraten")
ax[1].set_ylim(0)
ax[1].legend(frameon=False, loc="lower left")
for a in ax:
    a.axvspan(1, 1.1, color="#dddddd", zorder=0)
    a.set_xlabel("Jahre (grau: Beginn des zweiten Jahres, β wie im ersten)")
    a.set_xlim(0, 1.1)
    a.spines[["top", "right"]].set_visible(False)
fig.tight_layout()
fig.savefig("zwilling.png", dpi=170)

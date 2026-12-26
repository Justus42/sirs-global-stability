"""Figure results/wellen.png: force of infection relative to its equilibrium value, two allowed starts per example."""
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from simulate import example, EQ
T = {"A": 120, "D": 180, "B": 220}
name = {"A": "A: Schutz endet für alle nach genau 6 Zeiteinheiten", "D": "D: übliches SIRS-Modell, Ansteckungsdauer zufällig, danach Schutz genau 10",
        "B": "B: Schutz lässt bei jedem Menschen allmählich nach (über 8 Zeiteinheiten)"}
fig, ax = plt.subplots(3, 1, figsize=(8.5, 7.6), constrained_layout=True)
for a, nm in zip(ax, "ADB"):
    for I0, c, ls in ((.01, "#1f5fa8", "-"), (.5, "#d9822b", "-")):
        o = example(nm, I0, T[nm]); a.plot(o[:, 0], o[:, 2] / EQ[nm], color=c, ls=ls, lw=1.6, label="Start mit %d %% Infizierten" % round(100 * I0))
    a.axhline(1, color="#555555", lw=1, ls="--", label="Gleichgewicht"); a.set_xlim(0, T[nm]); a.set_ylim(0, 6)
    a.set_title(name[nm], fontsize=10.5, loc="left"); a.spines[["top", "right"]].set_visible(False)
ax[0].legend(frameon=False, ncol=3, fontsize=9, loc="upper right"); ax[1].set_ylabel("Ansteckungsgefahr, Gleichgewicht = 1"); ax[2].set_xlabel("Zeit (mittlere Ansteckungsdauer etwa 1)")
fig.savefig("results/wellen.png", dpi=170)

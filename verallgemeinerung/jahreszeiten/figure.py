"""results/jahreszeiten.png: two rhythms for one disease; rhythm by natural period."""
import glob
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from model import *

plt.rcParams.update({"font.size": 11, "axes.titlesize": 11, "axes.titlelocation": "left", "xtick.labelsize": 9,
                     "ytick.labelsize": 9, "legend.fontsize": 10, "axes.spines.top": False, "axes.spines.right": False})
fig, (a, b) = plt.subplots(2, 1, figsize=(7.2, 7.2), layout="constrained")

L, D, R, e = 4.8, 10, 1.3, 0.05
g, d = 365 / L, 1 / D
n = steps(R, g, e)
o = many(starts(60, 21), np.tile([R, g, d, e, 0, 0], (60, 1)), np.full(60, n), 3000, 1e-7)
for k, col, ls, lab in ((1, "#1f5fa8", "-", "Start A: jedes Jahr gleich"), (5, "#c65a11", "--", "Start B: große Welle alle 5 Jahre")):
    y, z = o[o[:, 0] == k][0, 4:]
    f = lambda t, s: [R * g * (1 + e * np.cos(TP * t)) * (1 - np.exp(s[0]) - s[1]) - g, g * np.exp(s[0]) - d * s[1]]
    t = np.linspace(0, 20, 4001)
    v = np.exp(solve_ivp(f, (0, 20), [np.log(y), z], t_eval=t, rtol=1e-9, atol=1e-11).y[0])
    a.plot(t, 1e5 * v, color=col, ls=ls, lw=1.6, label=lab)
a.set(xlabel="Jahre (lange nach dem Start)", ylabel="Ansteckende je 100.000", xlim=(0, 20), ylim=(0, 330),
      title="Gleiche grippeähnliche Raten, gleiche Jahreszeiten (±5 %), zwei verschiedene Starts")
a.set_xticks(range(0, 21, 5))
a.legend(frameon=False, loc="upper center", ncols=2)

q = np.vstack([np.loadtxt(x) for x in sorted(glob.glob("results/survey_*.txt"))])
edges = [0, 0.5, 0.75, 1.25, 1.75, 2.5, 3.5, 99]
names = ["unter 0,5", "0,5 bis\n0,75", "0,75 bis\n1,25", "1,25 bis\n1,75", "1,75 bis\n2,5", "2,5 bis\n3,5", "über 3,5"]
G = [q[(q[:, 3] >= lo) & (q[:, 3] < hi)] for lo, hi in zip(edges, edges[1:])]
for j, (col, lab) in enumerate((("#a9c6e3", "±10 %"), ("#1f5fa8", "±30 %"), ("#222222", "±60 %"))):
    v = [100 * np.mean(w[:, 4 + j] > 0) for w in G]
    for i in range(7):
        if v[i] == 0:
            b.text(i + (j - 1) * 0.27, 1.5, "0", ha="center", fontsize=9)
    b.bar(np.arange(7) + (j - 1) * 0.27, v, 0.25, color=col, edgecolor="#222222", lw=0.6, label=lab)
b.set_xticks(range(7), [f"{x}\n(n = {len(w)})" for x, w in zip(names, G)])
b.set(xlabel="Eigenperiode T0 ohne Jahreszeiten, in Jahren (n = Zahl der Ratensätze)", ylim=(0, 140),
      ylabel="Ratensätze mit mehrjährigem\noder unregelmäßigem Verlauf (%)",
      title=f"{len(q)} zufällige Ratensätze, je 8 Starts: Die Eigenperiode sortiert die Fälle")
b.set_yticks(range(0, 101, 20))
b.legend(frameon=False, loc="upper center", ncols=3, title="Schwankung der Ansteckung", title_fontsize=10)
fig.savefig("results/jahreszeiten.png", dpi=200)

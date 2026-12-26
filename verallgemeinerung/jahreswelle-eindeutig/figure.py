import re
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

e, c = np.array([[float(m[1]), float(m[3])] for m in
                 re.finditer(r"eps=([\d.]+): stable up to g/w=([\d.]+), unstable at ([\d.]+)",
                             open("results/cosine.txt").read())]).T
x = np.geomspace(0.01, 1, 100)
fig, ax = plt.subplots(figsize=(7.2, 4.4), dpi=200)
ax.fill_between(x * 100, 1, 2.9 / x, color="#cfe3f5", lw=0)
ax.fill_between(x * 100, 1, 2, color="#2f6fae", lw=0)
ax.plot(x * 100, 2.9 / x, color="#2f6fae", lw=1.5)
ax.plot(e * 100, c, "o-", color="#b5452c", lw=1.5, ms=5)
ax.set(xscale="log", yscale="log", xlim=(1, 100), ylim=(1, 600),
       xlabel="Stärke der Jahreszeit (± Prozent)", ylabel="Dauer der Immunität / Dauer der Infektion")
ax.set_xticks([1, 3, 10, 30, 100], ["1", "3", "10", "30", "100"])
ax.set_yticks([1, 2, 10, 100], ["1", "2", "10", "100"])
ax.text(1.15, 1.32, "Satz 1 (Handbeweis): genau eine Jahreswelle, jede Form der Jahreszeit", color="white", fontsize=8.5)
ax.text(1.3, 14, "nur gerechnet: nichts anderes gefunden", color="#1d4a77", fontsize=9)
ax.text(6, 95, "ab hier gibt es Raten, bei denen\ndie Jahreswelle instabil wird", color="#b5452c", fontsize=9)
ax.text(1.35, 88, "2,9 / Stärke", color="#2f6fae", fontsize=9, rotation=-32)
for s in ("top", "right"):
    ax.spines[s].set_visible(False)
fig.tight_layout()
fig.savefig("results/schwelle.png")

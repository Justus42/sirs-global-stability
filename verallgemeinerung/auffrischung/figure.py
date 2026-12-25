"""Figure for BERICHT.md. Usage: figure.py SIM_BINARY (reads results/threshold*.txt)."""
import os, re, subprocess, sys, tempfile
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from model import City

plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False,
                     "axes.titlelocation": "left", "axes.titlesize": 11, "axes.labelsize": 11, "legend.fontsize": 9})
SIM = sys.argv[1] if len(sys.argv) > 1 else "./simulate"
R0, T, cx, D = 2, 365, 1, .5
fig, (a, b) = plt.subplots(1, 2, figsize=(9.5, 3.9), layout="constrained")
for name, cv, col, ls in (("rein zufällig", 1, "#6B6B6B", "--"), ("±25 %", .25, "#1b6ca8", "-."), ("regelmäßig, ±10 %", .1, "#c4500e", "-")):
    M = City(R0, T, cx, cv=cv, amax=32768 if cv == 1 else 16384).for_doses(D / 365)["M"]
    with tempfile.TemporaryDirectory() as d:
        subprocess.run([SIM], input=f"t {R0} {T} {cx} 7 {M:.6f} {cv} 1.0 240 0.01 1 0 0\n", text=True, capture_output=True, env=dict(os.environ, TRACE=d))
        v = np.loadtxt(os.path.join(d, os.listdir(d)[0])); v = v if v.ndim == 1 else v[:, -1]
    y = 100 * v[-6 * 365:]
    a.plot(np.arange(len(y)) / 365, y, color=col, ls=ls, lw=1.8, label=name)
a.set(xlabel="Jahre (lange nach dem ersten Ausbruch)", ylabel="Infizierte (% der Bevölkerung)", ylim=(0, 1.45), xlim=(0, 6))
a.set_title("Regelmäßig: im Mittel weniger, aber in Wellen")
a.legend(loc="upper center", ncols=3, title="Abstände der Auffrischimpfung", handlelength=2.4, columnspacing=1.2)


def largest(file):
    rows = [re.findall(r"(?<!\S)(-|\d\.\d\d) *(?:\[[^\]]*\])?", l.split("R0=")[1].split(None, 1)[1]) for l in open(file) if l.startswith("T=")]
    assert len(rows) == 15 and all(len(r) == 7 for r in rows)
    return [100 * max(0 if q == "-" else float(q) for q in c) for c in zip(*rows)]


CX = [25, 35, 50, 70, 100, 140, 200]
for f, name, col, m, ls in (("results/threshold_leaky.txt", "Schutz lässt allmählich nach", "#1b6ca8", "s", "--"), ("results/threshold.txt", "Schutz ganz oder gar nicht", "#222222", "o", "-")):
    v = largest(f); print(name, v)
    b.plot(CX, v, color=col, marker=m, ls=ls, ms=6, lw=1.6, label=name)
b.set_xscale("log"); b.set_yscale("log")
b.set_xticks(CX, [str(c) for c in CX]); b.set_yticks([5, 10, 20, 50, 100], ["5", "10", "20", "50", "100"]); b.minorticks_off()
b.set(xlabel="Streuung der Schutzdauer (% des Mittelwerts)", ylabel="Streuung der Impfabstände (%)", ylim=(3.5, 135))
b.set_title("Über der Linie fand ich kein instabiles Gleichgewicht")
b.grid(alpha=.25); b.legend(loc="upper right")
fig.savefig("results/auffrischung.png", dpi=200)

"""How robust is the instability that distance.py finds with an extra age contrast of F?
usage: contrast.py MATRIX DISEASE F      reads results/distance; varies R0, blur of the age steps, sampling"""
import re
import sys
from core import *
import contacts as ct
import distance as ds

mat, dis, F = sys.argv[1:4]
line = [l for l in open("results/distance/%s-%s.txt" % (mat, dis)) if "F=%s " % F in l][0]
sus, inf = (np.array(eval(s))[ds.CLS] for s in re.findall(r"\[.*?\]", line))
R0 = float(re.search(r"R0=(\S+)", line)[1])
C, m = ds.matrix(mat), ds.model(dis.partition("~")[0].partition("@")[0])


def show(tag, C=C, R0=R0, sus=sus, inf=inf, m=m):
    o = analyse(m, C, R0, sus, inf)
    z = o["z"] if o["z"] is not None else complex("nan")
    print(mat, dis, "F=" + F, tag, "growth %.4f frequency %.3f unstable %d %s" % (z.real, z.imag, o["unstable"], o["count_ok"]), flush=True)
    return o["unstable"]


def blur(v, w):                                       # moving average of log v over 2w+1 one-year classes
    p = np.pad(np.log(v), w, mode="edge")
    return np.exp(np.convolve(p, np.ones(2 * w + 1) / (2 * w + 1), "valid"))


show("as found, R0 %.2f" % R0)
for r in (1.2, 1.5, 2, 3, 4, 6, 8, 12, 16):
    show("R0 %g" % r, R0=r)
for w in (1, 2, 3):
    show("steps blurred over %d years" % (2 * w + 1), sus=blur(sus, w), inf=blur(inf, w))
show("susceptibility only", inf=np.ones(85))
show("infectiousness only", sus=np.ones(85))
if mat == "polymod":
    rng = np.random.default_rng(5)
    v = [analyse(m, ct.polymod(rng=rng), R0, sus, inf)["unstable"] for _ in range(20)]
    print(mat, dis, "F=" + F, "participants redrawn: unstable in", sum(x > 0 for x in v), "of 20")

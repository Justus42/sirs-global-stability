"""Random parameter sets with real contact matrices: is the endemic steady state ever unstable?
usage: scan.py SET SEED COUNT [FIRST]   (ranges: ranges.py)"""
import sys
from core import *
import contacts as ct
from ranges import BOX, build, point

name, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
first = int(sys.argv[4]) if len(sys.argv) > 4 else 0
rng = np.random.default_rng([seed, sum(map(ord, name))])


def matrix():
    t = rng.integers(4)
    if t == 0:
        return "polymod-pooled-boot", ct.polymod(rng=rng)
    if t == 1:
        return "polymod-physical-boot", ct.polymod(physical=True, rng=rng)
    if t == 2:
        c = rng.choice([x for x in ct.ISO if x != "NL"])       # NL: only 257 participants with known age
        return "polymod-%s-boot" % c, ct.polymod(c, rng=rng, width=2)
    c = rng.choice(ct.countries())
    return "mistry-" + c, ct.mistry(c)


for q in range(count):
    cname, C = matrix()
    p = point(name, rng.uniform(size=len(BOX[name])))
    if q < first:
        continue
    m, sus, inf = build(name, p)
    o = analyse(m, C, p["R0"], sus, inf)
    z = o["z"] if o["z"] is not None else complex("nan")
    print(name, seed, q, cname, *("%s=%.4g" % kv for kv in p.items()),
          "ok=%d" % o["ok"], "unstable=%d" % o["unstable"], "count_ok=%d" % o["count_ok"],
          "re=%.5f" % z.real, "im=%.5f" % z.imag, "cond=%.1e" % o["st"].cond, sep="\t", flush=True)

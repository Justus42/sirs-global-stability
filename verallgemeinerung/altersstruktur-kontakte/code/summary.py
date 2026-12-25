"""Summary of results/scan/*.tsv"""
import glob
from collections import defaultdict
import numpy as np

sets = defaultdict(list)
for f in sorted(glob.glob("results/scan/*.tsv")):
    for l in open(f):
        c = l.rstrip("\n").split("\t")
        if c[-1].startswith("cond="):
            sets[c[0]].append(dict(x.split("=") for x in c[4:]) | {"matrix": c[3], "row": "%s %s" % (c[1], c[2])})
for s, R in sets.items():
    good = [r for r in R if r["ok"] == r["count_ok"] == "1"]
    osc = [r for r in good if r["im"] != "nan"]
    re = np.array([float(r["re"]) for r in osc])
    T = 2 * np.pi / np.array([float(r["im"]) for r in osc])
    print(f"{s}: {len(R)} cases, {len(good)} clean, unstable among clean: {sum(r['unstable'] != '0' for r in good)}")
    print(f"   leading oscillation found in {len(osc)}: growth rate per year min {re.min():.3f} median {np.median(re):.3f} max {re.max():.4f};"
          f" period in years 5/50/95 % {np.percentile(T, [5, 50, 95]).round(1).tolist()};"
          f" loss per period 5/50/95 % {(1 - np.exp(np.percentile(re * T, [95, 50, 5]))).round(2).tolist()}")
    for r in sorted(osc, key=lambda r: -float(r["re"]))[:3]:
        print("   closest:", {k: v for k, v in r.items() if k not in ("ok", "count_ok", "cond", "unstable")})
    none = [float(r["re"]) for r in good if r["im"] == "nan"]
    if none:
        print("   no oscillation found in", len(none), "; bounds", {str(v): none.count(v) for v in sorted(set(none))})
    for r in R:
        if r not in good:
            print("   not clean:", r)

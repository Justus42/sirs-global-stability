"""Run a family on all known exceptions: the certified cases of numerik/ (n = 2) without classical
weights. Usage: exceptions.py FAMILY [every k-th case] [dist ...]"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

from family import System, family
from search import search

HERE = os.path.dirname(os.path.abspath(__file__))
DISTS = ("moderate", "wide", "slow", "extreme")


def cases(dists=DISTS):
    out = []
    for d in dists:
        for c in json.load(open(f"{HERE}/../../numerik/results/p4_n2_{d}.json"))["not_feasible"]:
            out.append((d, c["k"], c["W"], c["gamma"], c["delta"]))
    return out


def run(a):
    (dist, k, W, g, d), name, reverse = a
    t0 = time.time()
    try:
        S = System(W, g, d, family(name), reverse)
        o = search(S, np.random.default_rng(k))
        return dist, k, o["status"], o["t"], o["it"], o.get("worst"), time.time() - t0
    except Exception as e:  # reported, never counted as a success
        return dist, k, "error " + repr(e)[:80], 0, 0, None, time.time() - t0


if __name__ == "__main__":
    name = sys.argv[1]
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    C = cases(sys.argv[3:] or DISTS)[::step]
    t0 = time.time()
    with Pool(4) as p:
        R = p.map(run, [(c, name, False) for c in C], chunksize=1)
    print(f"{name}: {len(C)} cases, {time.time()-t0:.0f}s")
    for d in DISTS:
        r = [x for x in R if x[0] == d]
        cnt = {}
        for x in r:
            cnt[x[2]] = cnt.get(x[2], 0) + 1
        if r:
            print(f"  {d:9s} {len(r):4d} {cnt}")
    bad = [x for x in R if x[2] != "feasible"]
    print("  not feasible:", " ".join(f"{x[0][0]}{x[1]}:{x[2][:5]}/{x[4]}" for x in bad[:40]))
    print("  slowest case: %.0fs" % max(x[6] for x in R))
    ok = [x[3] for x in R if x[2] == "feasible"]
    if ok:
        print("  margins t of the feasible ones, quantiles 0/10/50:", np.quantile(ok, [0, .1, .5]))

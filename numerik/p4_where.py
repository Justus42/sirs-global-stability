"""Where does the weight ansatz fail? Failure share (n = 2) by the ratio delta/gamma.
Re-samples the parameters of p4_weights.py from their seeds; reads results/."""
import json

import numpy as np

from model import DISTRIBUTIONS, sample_parameters

if __name__ == "__main__":
    bins = [0, 0.003, 0.01, 0.03, 0.1, 0.3, 1, np.inf]
    fail, total = np.zeros(7, int), np.zeros(7, int)
    for i, dist in enumerate(DISTRIBUTIONS):
        with open(f"results/p4_n2_{dist}.json") as f:
            data = json.load(f)
        bad = {r["k"] for r in data["not_feasible"] if r["status"] == "infeasible"}
        for k in range(data["cases"]):
            W, g, d = sample_parameters(np.random.default_rng([4, 2, i, k]), 2, dist)
            b = np.searchsorted(bins, max(d / g), side="right") - 1
            total[b] += 1
            fail[b] += k in bad
    for b in range(7):
        print(f"max delta/gamma in [{bins[b]}, {bins[b+1]}): {fail[b]} of {total[b]} infeasible")

"""Review of PR 4: the PR stores only 2 of its 2116 certificates. This script lets the
code of the PR produce them again (same seeds) and checks each with the independent
checker of sirs_exact.py. Usage: python pr004_recheck_all.py PATH_TO_numerik"""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from multiprocessing import Pool

import numpy as np

sys.path.insert(1, sys.argv[1])
from model import DISTRIBUTIONS, sample_parameters  # noqa: E402  (code under review)
from weights import System, find_weights  # noqa: E402  (code under review)

from sirs_exact import certify_nonneg  # noqa: E402


def job(a):
    n, dist, r = a
    rng = np.random.default_rng([4, n, list(DISTRIBUTIONS).index(dist), r["k"]])
    W, g, d = sample_parameters(rng, n, dist)
    same = W.tolist() == r["W"] and g.tolist() == r["gamma"] and d.tolist() == r["delta"]
    f = find_weights(System(W, g, d), rng)
    if f["status"] != "infeasible":
        return n, dist, r["k"], same, "status now " + f["status"], None
    ok, sums = certify_nonneg([[Q(v) for v in p] for p in W.tolist()], [Q(v) for v in g.tolist()],
                              [Q(v) for v in d.tolist()], list(zip(f["cert_y"], f["cert_z"])),
                              f["multipliers"])
    return n, dist, r["k"], same, "certified" if ok else "NOT certified", f["t"] == r["t"]


if __name__ == "__main__":
    jobs = []
    for n in (2, 3, 4):
        for dist in DISTRIBUTIONS:
            with open(f"{sys.argv[1]}/results/p4_n{n}_{dist}.json") as f:
                jobs += [(n, dist, r) for r in json.load(f)["not_feasible"]
                         if r["status"] == "infeasible"]
    with Pool(4) as p:
        out = p.map(job, jobs, chunksize=4)
    print("cases", len(out), "| parameters reproduced:", sum(o[3] for o in out),
          "| margin identical:", sum(o[5] is True for o in out))
    for n in (2, 3, 4):
        print(n, dict(Counter(o[4] for o in out if o[0] == n)))
    print("deviating:", [o for o in out if o[4] != "certified"])

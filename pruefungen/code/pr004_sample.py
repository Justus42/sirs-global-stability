"""Review of PR 4: own search and own certificates on a random sample of the cases.
Usage: python pr004_sample.py PATH_TO_numerik infeasible|undecided|feasible PER_GROUP [N,N]

infeasible: cases reported without weights; an own rigorous certificate is sought.
feasible:   cases reported with weights (parameters re-sampled from the stated seeds);
            an own certificate there would refute the report.
"""
import json
import random
import sys
from collections import Counter
from fractions import Fraction as Q
from multiprocessing import Pool

import numpy as np

from sirs_exact import Search, certify_nonneg

ROOT, MODE, M = sys.argv[1], sys.argv[2], int(sys.argv[3])
SIZES = [int(v) for v in sys.argv[4].split(",")] if len(sys.argv) > 4 else [2, 3, 4]
DIST = {"moderate": [(.1, 10), (.1, 10), (.1, 10)], "wide": [(.01, 100), (.1, 10), (1e-3, 10)],
        "slow": [(.1, 100), (.3, 3), (1e-3, .1)], "extreme": [(1e-3, 1e3), (.01, 100), (1e-4, .1)]}


def resample(n, dist, k):
    """Parameters of case k, following the seeds and order given in the PR."""
    rng = np.random.default_rng([4, n, list(DIST).index(dist), k])
    draw = lambda b, size: np.exp(rng.uniform(np.log(b[0]), np.log(b[1]), size))
    while True:
        W, g, d = draw(DIST[dist][0], (n, n)), draw(DIST[dist][1], n), draw(DIST[dist][2], n)
        if max(abs(np.linalg.eigvals(W / g[:, None]))) > 1:
            return W.tolist(), g.tolist(), d.tolist()


def job(a):
    n, dist, k, (W, g, d) = a
    try:
        S = Search(W, g, d, seed=k)
        kind, q, lam = S.run()
        if kind == "none":
            ok = certify_nonneg([[Q(v) for v in r] for r in W], [Q(v) for v in g],
                                [Q(v) for v in d], *S.certificate(q, lam))[0]
            kind = "none, certified" if ok else "none, not certified"
    except Exception as e:
        kind = "error " + type(e).__name__
    return n, dist, k, kind


if __name__ == "__main__":
    rnd, jobs = random.Random(20261222), []
    for n in SIZES:
        for dist in DIST:
            with open(f"{ROOT}/results/p4_n{n}_{dist}.json") as f:
                data = json.load(f)
            other = {r["k"]: r for r in data["not_feasible"]}
            for r in list(other.values())[:3]:  # seeds reproduce the stored parameters
                assert np.allclose(resample(n, dist, r["k"])[0], r["W"], rtol=1e-12)
            if MODE == "feasible":
                pool = [(k, None) for k in range(data["cases"]) if k not in other]
            else:
                pool = [(k, (r["W"], r["gamma"], r["delta"])) for k, r in other.items()
                        if r["status"] == MODE]
            for k, p in rnd.sample(pool, min(M, len(pool))):
                jobs.append((n, dist, k, p or resample(n, dist, k)))
    with Pool(4) as p:
        out = p.map(job, jobs, chunksize=1)
    for n in SIZES:
        for dist in DIST:
            c = Counter(o[3] for o in out if o[:2] == (n, dist))
            if c:
                print(n, dist, dict(c), flush=True)
    print("total", dict(Counter(o[3] for o in out)))
    want = {"infeasible": "none, certified", "feasible": "weights"}.get(MODE)
    print("deviating:", [o for o in out if o[3] != want] if want else out)

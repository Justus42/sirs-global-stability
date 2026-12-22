"""Which share of random rates satisfies B? Same 4 x 2000 cases as numerik/p4_weights.py (n = 2).

Compared with the result files of numerik: "none" = proven there that no weights >= 0 exist,
"found" = weights found numerically there (a hint, no proof).
"""
import json
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from condition import (DISTRIBUTIONS, condition_B, coupling_ratios, equilibrium,
                       sample_parameters, weights_work)

RESULTS = Path(__file__).resolve().parents[2] / "numerik" / "results"


def case(args):
    dist, k = args
    p = sample_parameters(np.random.default_rng([4, 2, list(DISTRIBUTIONS).index(dist), k]), 2, dist)
    e = equilibrium(*p)
    Q = coupling_ratios(*p, *e)
    return bool((p[2] >= 0.75 * p[1]).all()), bool(condition_B(Q)), bool(weights_work(Q, e[2]))


if __name__ == "__main__":
    print("n = 2, log-uniform rates, only R0 > 1, 2000 cases each")
    with Pool() as pool:
        for dist in DISTRIBUTIONS:
            other = {r["k"]: r["status"] for r in
                     json.loads((RESULTS / f"p4_n2_{dist}.json").read_text())["not_feasible"]}
            none = np.array([other.get(k) == "infeasible" for k in range(2000)])
            found = np.array([k not in other for k in range(2000)])
            rates, B, sharp = np.array(pool.map(case, [(dist, k) for k in range(2000)], chunksize=20)).T
            print(f"{dist}: delta >= 3/4 gamma {rates.sum()}, B {B.sum()}, these weights work (grid) {sharp.sum()}, "
                  f"found by numerik {found.sum()}, none {none.sum()}; B and none {(B & none).sum()}, "
                  f"rates without B {(rates & ~B).sum()}, B without sharp {(B & ~sharp).sum()}", flush=True)

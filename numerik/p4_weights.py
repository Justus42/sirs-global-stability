"""Point 4: do weights a, b, c exist? Usage:
    python p4_weights.py controls
    python p4_weights.py example
    python p4_weights.py run N_CITIES DISTRIBUTION CASES
Every "infeasible" is confirmed by an exact rational certificate.
"""
import json
import sys
from collections import Counter
from multiprocessing import Pool

import numpy as np
from scipy.optimize import differential_evolution

from certificates import verify
from model import DISTRIBUTIONS, sample_parameters
from weights import System, adversary, decode, find_weights, unit

EXAMPLE = (np.array([[11.308, 10.113], [33.151, 3.262]]),
           np.array([2.965, 1.509]), np.array([0.094, 0.176]))


def case(args):
    n, dist, k = args
    rng = np.random.default_rng([4, n, list(DISTRIBUTIONS).index(dist), k])
    p = sample_parameters(rng, n, dist)
    S = System(*p)
    r = find_weights(S, rng)
    rec = dict(k=k, status=r["status"], t=r["t"], iterations=r["iterations"])
    if r["status"] != "feasible":
        rec.update(W=p[0].tolist(), gamma=p[1].tolist(), delta=p[2].tolist())
    if r["status"] == "infeasible":
        rec["certified"] = verify(*p, S.y, r["cert_y"], r["cert_z"], r["multipliers"])[0]
        # where do the witnesses sit?
        size = np.max(np.array(r["cert_y"]) / S.y, axis=1)
        rec["witness_near_y0"] = int(np.sum(size < 1e-2))
        rec["witnesses"] = len(size)
    return rec


def run(n, dist, m):
    with Pool() as pool:
        recs = pool.map(case, [(n, dist, k) for k in range(m)], chunksize=5)
    bad = [r for r in recs if r["status"] == "infeasible"]
    tf = [r["t"] for r in recs if r["status"] == "feasible"]
    out = dict(n=n, distribution=dist, rates=DISTRIBUTIONS[dist], cases=m,
               status=dict(Counter(r["status"] for r in recs)),
               certified=sum(r["certified"] for r in bad),
               with_witness_near_y0=sum(r["witness_near_y0"] > 0 for r in bad),
               smallest_feasible_margin=min(tf, default=None),
               margin_of_infeasible=[min((r["t"] for r in bad), default=None),
                                     max((r["t"] for r in bad), default=None)],
               not_feasible=[r for r in recs if r["status"] != "feasible"])
    with open(f"results/p4_n{n}_{dist}.json", "w") as f:
        json.dump(out, f)
    print({k: v for k, v in out.items() if k != "not_feasible"}, flush=True)


def example():
    """Exact certificates for the example of ZIEL.md and for two identical cities
    with W of rank one."""
    identical = (np.full((2, 2), 5.0), np.array([1.0, 1.0]), np.array([0.01, 0.01]))
    for name, p in (("example", EXAMPLE), ("identical", identical)):
        S = System(*p)
        r = find_weights(S, np.random.default_rng(4))
        ok, low = verify(*[q.tolist() for q in p], S.y, r["cert_y"], r["cert_z"], r["multipliers"])
        out = dict(W=p[0].tolist(), gamma=p[1].tolist(), delta=p[2].tolist(),
                   x_star=S.x.tolist(), y_star=S.y.tolist(), z_star=S.z.tolist(),
                   status=r["status"], margin=r["t"], certificate_exactly_valid=ok,
                   lower_bound=low, y=r["cert_y"], z=r["cert_z"], multipliers=r["multipliers"])
        with open(f"results/p4_{name}_certificate.json", "w") as f:
            json.dump(out, f, indent=1)
        print(name, r["status"], r["t"], "exactly valid:", ok)


def controls():
    rng = np.random.default_rng(40)
    # 1. one city: explicit weights are proven to work, so weights must be found
    ok = sum(find_weights(System(*sample_parameters(rng, 1, d)), rng)["status"] == "feasible"
             for d in DISTRIBUTIONS for _ in range(50))
    print(f"control 1, one city, weights found: {ok} of 200")
    # 2. time-reversed flow: V must increase, so every search must fail, with t < 0
    ok = sum(find_weights(System(*sample_parameters(rng, 2, d), reverse=True), rng)["status"]
             == "infeasible" for d in DISTRIBUTIONS for _ in range(50))
    print(f"control 2, reversed flow, infeasible reported: {ok} of 200")
    # 3. the exact checker must reject the certificate after swapping the two cities' rates
    S = System(*EXAMPLE)
    r = find_weights(S, rng)
    good = verify(*EXAMPLE, S.y, r["cert_y"], r["cert_z"], r["multipliers"])
    P = (EXAMPLE[0], EXAMPLE[1] * 0 + 1.0, EXAMPLE[2] * 0 + 1.0)
    T = System(*P)
    bad = verify(*P, T.y, r["cert_y"], r["cert_z"], r["multipliers"])
    print("control 3, certificate valid for the example / for other rates:", good[0], bad[0])
    # 4. second optimiser: differential evolution tries to break weights called feasible
    broken = tested = 0
    for d in DISTRIBUTIONS:
        for _ in range(15):
            S = System(*sample_parameters(rng, 2, d))
            r = find_weights(S, rng)
            if r["status"] != "feasible":
                continue
            w = np.array(r["w"]) / S.scale
            f = lambda q: -(unit(S.phi(*decode(q.T.reshape(-1, 4), 2))) @ w)
            de = differential_evolution(f, [(-40, -1e-9)] * 2 + [(-25, 25)] * 2, seed=1,
                                        maxiter=300, popsize=25, tol=0, polish=False,
                                        vectorized=True, updating="deferred")
            tested += 1
            broken += de.fun < 0
    print(f"control 4, weights broken by differential evolution: {broken} of {tested}")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "run":
        run(int(sys.argv[2]), sys.argv[3], int(sys.argv[4]))
    else:
        dict(controls=controls, example=example)[mode]()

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
from weights import H_MAX, System, adversary, decode, find_weights, unit

EXAMPLE = (np.array([[11.308, 10.113], [33.151, 3.262]]),
           np.array([2.965, 1.509]), np.array([0.094, 0.176]))


def case(args):
    n, dist, k = args
    rng = np.random.default_rng([4, n, list(DISTRIBUTIONS).index(dist), k])
    p = sample_parameters(rng, n, dist)
    S = System(*p)
    r = find_weights(S, rng)
    proof = lambda r: verify(*p, S.y, r["cert_y"], r["cert_z"], r["multipliers"])[0]
    # Rounding of x near 1e-13 can spoil a certificate: retry with other seeds.
    # "infeasible" is only reported with an exactly valid certificate.
    for retry in range(6):
        if r["status"] != "infeasible" or proof(r):
            break
        r = find_weights(S, np.random.default_rng([46, n, k, retry]))
    if r["status"] == "infeasible" and not proof(r):
        r["status"] = "undecided"
    rec = dict(k=k, status=r["status"], t=r["t"], iterations=r["iterations"])
    if r["status"] != "feasible":
        rec.update(W=p[0].tolist(), gamma=p[1].tolist(), delta=p[2].tolist())
    if r["status"] == "infeasible":
        rec["certified"] = True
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
    """Must pass before any search; exits with an error otherwise."""
    rng = np.random.default_rng(40)
    passed = []

    def result(text, got, want):
        passed.append(got == want)
        print(f"{text}: {got} (required {want})", flush=True)

    # 1. one city: explicit weights are proven to work, so weights must be found
    ok = sum(find_weights(System(*sample_parameters(rng, 1, d)), rng)["status"] == "feasible"
             for d in DISTRIBUTIONS for _ in range(50))
    result("control 1, one city, weights found", ok, 200)
    # 2. time-reversed flow: V must increase, so every search must fail, with t < 0
    ok = sum(find_weights(System(*sample_parameters(rng, 2, d), reverse=True), rng)["status"]
             == "infeasible" for d in DISTRIBUTIONS for _ in range(50))
    result("control 2, reversed flow, infeasible reported", ok, 200)
    # 3. the exact checker accepts the example and rejects its certificate for other rates
    S = System(*EXAMPLE)
    r = find_weights(S, rng)
    good = verify(*EXAMPLE, S.y, r["cert_y"], r["cert_z"], r["multipliers"])
    P = (EXAMPLE[0], EXAMPLE[1] * 0 + 1.0, EXAMPLE[2] * 0 + 1.0)
    T = System(*P)
    bad = verify(*P, T.y, r["cert_y"], r["cert_z"], r["multipliers"])
    result("control 3, certificate valid for the example / for other rates",
           (good[0], bad[0]), (True, False))
    # 4. cases from the review of pull request 4: an earlier version accepted false
    #    weights, because only one city is near y = 0 in the violating state
    with open("reviewer_cases.json") as f:
        cases = json.load(f)
    hits = proven = 0
    for c in cases:
        p = [np.array(c[a]) for a in ("W", "gamma", "delta")]
        S = System(*p)
        w = np.array(c["false_weights"]) / S.scale
        hits += sum(adversary(S, w / w.sum(), np.random.default_rng([44, s]), m=60000, top=300,
                              rounds=60)[1].max() > 0 for s in range(20))
        for s in range(5):
            r = find_weights(S, np.random.default_rng([45, s]))
            proven += (r["status"] == "infeasible" and
                       verify(*p, S.y, r["cert_y"], r["cert_z"], r["multipliers"])[0])
    result("control 4, reviewer cases, false weights refuted (3 cases, 20 seeds)", hits, 60)
    result("control 4, reviewer cases, proven infeasible (3 cases, 5 seeds)", proven, 15)
    # 5. second optimiser: differential evolution tries to break weights called feasible
    for n in (2, 3):
        broken = tested = 0
        for d in DISTRIBUTIONS:
            for _ in range(12):
                S = System(*sample_parameters(rng, n, d))
                r = find_weights(S, rng)
                if r["status"] != "feasible":
                    continue
                w = np.array(r["w"]) / S.scale
                f = lambda q: -(unit(S.phi(*decode(q.T.reshape(-1, 2 * n), n))) @ w)
                de = differential_evolution(f, [(-40, -1e-9)] * n + [(-H_MAX, H_MAX)] * n, seed=1,
                                            maxiter=200 * n - 100, popsize=20, tol=0, polish=False,
                                            vectorized=True, updating="deferred")
                tested += 1
                broken += de.fun < 0
        result(f"control 5, n={n}, weights broken by differential evolution, {tested} tested",
               broken, 0)
    if not all(passed):
        sys.exit("CONTROL FAILED")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "run":
        run(int(sys.argv[2]), sys.argv[3], int(sys.argv[4]))
    else:
        dict(controls=controls, example=example)[mode]()

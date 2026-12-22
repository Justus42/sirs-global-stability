"""Follow-up review of PR 4 (second version). Usage:
    python pr004_followup.py PATH_TO_numerik OLD_RESULTS_DIR new|proofs|limit|reseed [PER_GROUP [N,N]]

new:    cases that moved to "infeasible": own search with own exact certificate, and
        the certificate of the PR, both checked by sirs_exact.py
proofs: certificates of the PR for a random sample of all infeasible cases
limit:  the pairs in "extreme" where the PR's search misses a proven violation
reseed: the PR's search with NEW random numbers on cases counted as "weights found";
        a certificate that sirs_exact.py accepts there refutes the count
"""
import json
import random
import sys
from collections import Counter
from fractions import Fraction as Q
from multiprocessing import Pool

import numpy as np

ROOT, OLD, MODE = sys.argv[1:4]
M = int(sys.argv[4]) if len(sys.argv) > 4 else 100
SIZES = [int(v) for v in sys.argv[5].split(",")] if len(sys.argv) > 5 else [2, 3, 4]
sys.path.insert(1, ROOT)
from model import DISTRIBUTIONS, sample_parameters  # noqa: E402  (code under review)
from p3_critical_state import explicit_weights  # noqa: E402  (code under review)
from weights import System, adversary, find_weights  # noqa: E402  (code under review)

from sirs_exact import Search, certify_nonneg  # noqa: E402

DIST = list(DISTRIBUTIONS)


def exact(p):
    return [[Q(v) for v in r] for r in p[0].tolist()], *[[Q(v) for v in a.tolist()] for a in p[1:]]


def own(p, seeds):
    """Own search; ('certified', seed) as soon as one own certificate is exactly valid."""
    last = "?"
    for s in seeds:
        S = Search(*[a.tolist() for a in p], seed=s)
        kind, q, lam = S.run()
        if kind == "none" and certify_nonneg(*exact(p), *S.certificate(q, lam))[0]:
            return "certified"
        last = kind
    return last


def job(a):
    n, dist, k = a
    rng = np.random.default_rng([4, n, DIST.index(dist), k])
    p = sample_parameters(rng, n, dist)
    S = System(*p)
    if MODE == "reseed":
        r = find_weights(S, np.random.default_rng([822, n, DIST.index(dist), k]))
        if r["status"] == "infeasible":
            ok = certify_nonneg(*exact(p), list(zip(r["cert_y"], r["cert_z"])), r["multipliers"])[0]
            return a, f"infeasible, certificate valid: {ok}"
        return a, r["status"]
    r, theirs = find_weights(S, rng), False
    for retry in range(7):  # same retry rule as p4_weights.case
        if r["status"] != "infeasible":
            break
        theirs = certify_nonneg(*exact(p), list(zip(r["cert_y"], r["cert_z"])), r["multipliers"])[0]
        if theirs or retry == 6:
            break
        r = find_weights(S, np.random.default_rng([46, n, k, retry]))
    return a, f"PR certificate valid: {theirs}" + (
        f", own search: {own(p, range(4))}" if MODE == "new" else "")


def statuses(folder):
    out = {}
    for n in (2, 3, 4):
        for d in DIST:
            with open(f"{folder}/p4_n{n}_{d}.json") as f:
                r = json.load(f)
            bad = {q["k"]: q["status"] for q in r["not_feasible"]}
            out.update({(n, d, k): bad.get(k, "feasible") for k in range(r["cases"])})
    return out


def limit():
    """Same 200 pairs as p3_critical_state.random_pairs; best state for z = z*, y -> 0."""
    rng = np.random.default_rng([3, DIST.index("extreme")])
    missed = []
    for _ in range(200):
        p = sample_parameters(rng, 2, "extreme")
        S = System(*p)
        w = explicit_weights(S)
        if adversary(S, w, rng)[1].max() > 1e-9:
            continue
        s = 1 + S.y / S.x
        t = np.sqrt(s[1] / s[0])
        best = -1
        for rho in 10.0 ** -np.arange(1, 16):
            r = S.phi(rho * S.y[None] * np.array([[1, t]]), S.z[None])[0]
            best = max(best, r @ w / np.linalg.norm(r))
        missed.append(best)
    print("missed pairs:", len(missed), "| normalised V' at the critical state:",
          sorted(f"{v:.1e}" for v in missed))


if __name__ == "__main__":
    if MODE == "limit":
        limit()
        sys.exit()
    now, old = statuses(f"{ROOT}/results"), statuses(OLD)
    if MODE == "new":
        jobs = [k for k in now if now[k] == "infeasible" != old[k]]
    else:
        want, jobs = ("infeasible" if MODE == "proofs" else "feasible"), []
        for n in SIZES:
            for d in DIST:
                c = [k for k in now if k[:2] == (n, d) and now[k] == want]
                jobs += random.Random(822).sample(c, min(M, len(c)))
    with Pool(4) as pool:
        out = pool.map(job, jobs, chunksize=1)
    print(MODE, len(out), dict(Counter(o[1] for o in out)))
    if MODE == "new":
        print(dict(Counter(k[0] for k in jobs)))
    good = {"new": "PR certificate valid: True, own search: certified",
            "proofs": "PR certificate valid: True", "reseed": "feasible"}[MODE]
    print("deviating:", [o for o in out if o[1] != good])

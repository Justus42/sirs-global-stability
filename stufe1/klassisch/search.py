"""Try to refute "B implies V' <= 0" by a search over states. Usage: python search.py

Positive controls come first and stop the run if they fail:
  1. the old weights of ZIEL.md must be refuted for different cities,
  2. the new weights must be refuted where the sharp test says that they fail,
  3. a violation with only ONE city near y = 0 must be found.
Then: random rates satisfying B, and rates just inside the boundary of B.
A violation is V' > 1e-12 * (sum of absolute values of its terms), in extended precision.
"""
import sys
from multiprocessing import Pool

import numpy as np

from condition import (DISTRIBUTIONS, condition_B, coupling_ratios, equilibrium, old_weights,
                       sample_parameters, vdot, weights, weights_work)

TOL = 1e-12


def simplex(u, h):
    """(log y, logit of z/(1-y)) -> y, x, z without cancellation in x."""
    y = np.exp(np.minimum(u, -1e-9))
    return y, (1 - y) / (1 + np.exp(h)), (1 - y) / (1 + np.exp(-h))


def search(p, e, w, rng, m=6000, rounds=60, one_only=False):
    """Largest V'/(sum of absolute terms) found, and the state."""
    x, y, z = e
    star = np.r_[np.log(y), np.log(z / x)]
    k = m // 6
    wide = lambda s: np.hstack([-rng.exponential(4, (s, 2)), rng.logistic(size=(s, 2)) * 3])
    start = [wide(k)]
    near = star + rng.normal(size=(k, 4)) * 10 ** rng.uniform(-3, 0.7, (k, 1))
    start.append(near)
    # both cities near y = 0, with the critical ratio of the infection levels
    both = wide(2 * k)
    both[k:, 2:] = star[2:] + rng.normal(size=(k, 2)) * 10 ** rng.uniform(-2, 0.7, (k, 1))
    s = 1 / (1 + np.exp(both[:, 2:])) / (1 - z)
    rho = -rng.uniform(1, 25, 2 * k)
    both[:, 0] = np.log(y[0]) + rho
    both[:, 1] = np.log(y[1]) + rho + np.log(s[:, 1] / s[:, 0]) / 2
    start.append(both)
    # only one city near y = 0, the other ordinary
    for i in (0, 1):
        one = star + rng.normal(size=(k, 4)) * 10 ** rng.uniform(-2, 0.5, (k, 1))
        one[:, i] = np.log(y[i]) - rng.uniform(1, 25, k)
        one[:, 2 + i] = rng.logistic(size=k) * 4
        start.append(one)

    if one_only:
        start = start[-2:]

    def f(q):
        Y, X, Z = simplex(q[:, :2], q[:, 2:])
        v, size = vdot(p, e, w, Y, X, Z)
        v = np.asarray(v / size, float)
        if one_only:  # stay where one city is near y = 0 and the other is not
            r = np.sort(Y / y, axis=1)
            v[(r[:, 0] > 1e-2) | (r[:, 1] < 1e-1)] = -1
        return v

    q = np.clip(np.vstack(start), -40, 40)
    val = f(q)
    ends = np.cumsum([len(s) for s in start])
    pick = np.concatenate([a + np.argsort(-val[a:b])[:10] for a, b in zip(ends - [len(s) for s in start], ends)])
    q, val = q[pick], val[pick]
    step = np.ones(len(q))
    for _ in range(rounds):
        noise = rng.normal(size=(len(q), 16, 4)) * 10 ** -rng.uniform(0, 3, (len(q), 16, 4))
        prop = np.clip(q[:, None] + noise * step[:, None, None], -40, 40)
        v = f(prop.reshape(-1, 4)).reshape(len(q), 16)
        b = v.argmax(1)
        best = v[np.arange(len(q)), b]
        up = best > val
        q[up], val[up] = prop[np.arange(len(q)), b][up], best[up]
        step *= np.where(up, 1.5, 0.6)
    j = val.argmax()
    return val[j], q[j]


def system(rng, dist):
    p = sample_parameters(rng, 2, dist)
    e = equilibrium(*p)
    return p, e, coupling_ratios(*p, *e)


def job(args):
    kind, dist, k = args
    rng = np.random.default_rng([71, ["old", "fail", "B", "edge"].index(kind),
                                 list(DISTRIBUTIONS).index(dist), k])
    while True:
        p, e, Q = system(rng, dist)
        if kind == "old":
            r = e[1] / e[0]
            if abs(np.log(r[0] / r[1])) > 0.3:
                break
        elif kind == "fail":
            if not weights_work(Q / 1.02, e[2]):  # fails with 2 % to spare
                break
        elif condition_B(Q) and (kind == "B" or max(Q[0] + Q[1] / 4, Q[1] + Q[0] / 4) > 0.9):
            break
    w = (old_weights if kind == "old" else weights)(*p, *e)
    val, q = search(p, e, w, rng)
    return val, bool((np.exp(q[:2]) / e[1] < 1e-2).any())


def batch(pool, kind, m):
    out = {}
    for dist in DISTRIBUTIONS:
        r = pool.map(job, [(kind, dist, k) for k in range(m)], chunksize=2)
        out[dist] = (int(sum(v > TOL for v, _ in r)), max(v for v, _ in r))
    return out


def one_city_control():
    """Weights with a_0 and b_0 far too small. They fail where city 0 is near y = 0 and almost all
    immune while city 1 is ordinary; the search must find such a state when it is confined to
    states with only one city near y = 0."""
    p = (np.array([[1., 2.], [1., 4.]]), np.array([1., 3.]), np.array([1., 1.]))
    e = equilibrium(*p)
    a, b, c = weights(*p, *e)
    val, q = search(p, e, (a * [1e-2, 1], b * [1e-2, 1], c), np.random.default_rng(0), one_only=True)
    ratio = np.exp(q[:2]) / e[1]
    return bool(val > TOL and ratio[0] < 1e-2 and ratio[1] > 1e-1)


if __name__ == "__main__":
    with Pool() as pool:
        old, fail = batch(pool, "old", 50), batch(pool, "fail", 50)
        print("control 1, old weights, different cities, refuted (of 50):", {d: r[0] for d, r in old.items()})
        print("control 2, new weights where the sharp test fails, refuted (of 50):", {d: r[0] for d, r in fail.items()})
        print("control 3, one city near y = 0:", one_city_control(), flush=True)
        if min(r[0] for r in [*old.values(), *fail.values()]) < 48 or not one_city_control():
            sys.exit("CONTROL FAILED")
        for kind, text in (("B", "random rates with B"), ("edge", "rates at the boundary of B")):
            for d, (hits, top) in batch(pool, kind, 250).items():
                print(f"{text}, {d}: {hits} of 250 refuted, largest normalised V' {top:.1e}", flush=True)

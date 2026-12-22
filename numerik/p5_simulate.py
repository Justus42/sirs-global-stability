"""Point 5: simulations. Usage: python p5_simulate.py controls | run DISTRIBUTION CASES | failures

Integrates (log y, z) with LSODA, so y may fall to e^-1000 without underflow.
A run counts as converged when |log(y/y*)| and |z/z*-1| are all below 1e-4 and the
equilibrium is linearly stable. (1e-6 was too strict: with very weak damping the
integration error alone keeps a proven one-city case at 1e-5.) Time is measured in units of the slowest linear
decay time 1/sigma. Optional: k > 1 immune stages (rate k*delta each); with many
stages the endemic state can lose stability, which serves as control.
"""
import json
import sys
from collections import Counter
from multiprocessing import Pool

import numpy as np
from scipy.integrate import solve_ivp

from model import DISTRIBUTIONS, equilibrium, jacobian, sample_parameters


def stage_jacobian(W, gamma, delta, x, y, k):
    if k == 1:
        return jacobian(W, gamma, delta, x, y)
    n = len(gamma)
    J = np.zeros((n * (k + 1),) * 2)
    g = W @ y
    J[:n, :n] = x[:, None] * W - np.diag(gamma + g)
    for s in range(1, k + 1):
        J[:n, s * n:(s + 1) * n] = -np.diag(g)
        J[s * n:(s + 1) * n, s * n:(s + 1) * n] = -np.diag(k * delta)
        J[s * n:(s + 1) * n, (s - 1) * n:s * n] = np.diag(gamma if s == 1 else k * delta)
    return J


def integrate(rhs, T, s, n):
    """One time span; a result is accepted only if it stays in the simplex."""
    for method in ("LSODA", "Radau", "BDF"):
        try:
            with np.errstate(all="ignore"):
                sol = solve_ivp(rhs, (0, T), s, method=method, rtol=1e-9, atol=1e-11)
        except ValueError:  # non-finite intermediate state
            continue
        if sol.success and np.all(np.isfinite(sol.y)):
            y, z = np.exp(np.minimum(sol.y[:n], 1)), sol.y[n:]
            total = y + z.reshape(-1, n, z.shape[1]).sum(0)
            if z.min() > -1e-7 and total.max() < 1 + 1e-7:
                return sol
    return None


def simulate(W, gamma, delta, y0, z0, k=1, chunks=15, tol=1e-4):
    n = len(gamma)
    xs, ys, zs = equilibrium(W, gamma, delta)
    ev = np.linalg.eigvals(stage_jacobian(W, gamma, delta, xs, ys, k))
    lead = ev[np.argmax(ev.real)]
    sigma = lead.real

    def rhs(t, s):
        u, z = s[:n], s[n:].reshape(k, n)
        y = np.exp(np.minimum(u, 50))
        du = (1 - y - z.sum(0)) * (W * np.exp(np.minimum(u - u[:, None], 600))).sum(1) - gamma
        inflow = np.vstack([gamma * y, k * delta * z[:-1]])
        return np.concatenate([du, (inflow - k * delta * z).ravel()])

    s = np.concatenate([np.log(y0), np.tile(z0 / k, k)])
    T = 10 / abs(sigma)
    lowest = np.inf
    for c in range(chunks):
        sol = integrate(rhs, T, s, n)
        if sol is None:
            return dict(result="solver failure", lead=(lead.real, lead.imag))
        s = sol.y[:, -1]
        lowest = min(lowest, sol.y[:n].min())
        err = max(np.max(abs(s[:n] - np.log(ys))),
                  np.max(abs(s[n:].reshape(k, n) * k / zs - 1)))
        if err < tol and sigma < 0:
            break
    return dict(result="converged" if err < tol and sigma < 0 else "not converged",
                error=float(err), chunks=c + 1, min_log10_y=float(lowest / np.log(10)),
                lead=(float(lead.real), float(lead.imag)))


def starts(rng, n):
    """Outbreak in one city; random interior state; almost fully immune."""
    y = np.full(n, 1e-12)
    y[rng.integers(n)] = 1e-3
    yield "outbreak", y, np.full(n, 1e-9)
    p = rng.dirichlet(np.ones(3), n)
    yield "interior", p[:, 0], p[:, 1]
    z = 1 - 10 ** rng.uniform(-3, -0.5, n)
    yield "immune", (1 - z) * 10 ** rng.uniform(-8, -1, n), z


def case(args):
    dist, k = args
    rng = np.random.default_rng([5, list(DISTRIBUTIONS).index(dist), k])
    n = 2 + k % 5
    topology = ("full", "cycle", "sparse")[k // 5 % 3]
    p = sample_parameters(rng, n, dist, topology)
    return check(p, rng, dict(k=k, n=n, topology=topology))


def check(p, rng, info):
    try:
        runs = [dict(start=name, **simulate(*p, y0, z0)) for name, y0, z0 in starts(rng, len(p[1]))]
    except ArithmeticError as e:
        runs = [dict(start="-", result=str(e), lead=(0, 0))]
    return dict(info, runs=runs, W=p[0].tolist(), gamma=p[1].tolist(), delta=p[2].tolist())


def report(recs, name, extra):
    runs = [r for c in recs for r in c["runs"]]
    good = [r for r in runs if r["result"] == "converged"]
    damping = [-r["lead"][0] / abs(r["lead"][1]) for r in runs if r["lead"][1] != 0]
    out = dict(extra, networks=len(recs), runs=len(runs),
               results=dict(Counter(r["result"] for r in runs)),
               unstable_equilibria=sum(c["runs"][0]["lead"][0] >= 0 for c in recs),
               by_topology=dict(Counter(c.get("topology", "-") for c in recs)),
               min_log10_y=min((r["min_log10_y"] for r in good), default=None),
               max_chunks=max((r["chunks"] for r in good), default=None),
               weakest_damping_ratio=min(damping, default=None),
               not_converged=[c for c in recs if any(r["result"] != "converged" for r in c["runs"])])
    with open(f"results/p5_{name}.json", "w") as f:
        json.dump(out, f)
    print({a: b if a != "not_converged" else len(b) for a, b in out.items()}, flush=True)


def failure_case(args):
    k, rec = args
    p = tuple(np.array(rec[a]) for a in ("W", "gamma", "delta"))
    return check(p, np.random.default_rng([55, k]), dict(k=k, n=len(rec["gamma"])))


def controls():
    # known case, one city: must converge
    rng = np.random.default_rng(50)
    c = Counter()
    for dist in DISTRIBUTIONS:
        for _ in range(10):
            p = sample_parameters(rng, 1, dist)
            c.update(simulate(*p, y0, z0)["result"] for _, y0, z0 in starts(rng, 1))
    print("control 1, one city:", dict(c))
    passed = c["converged"] == c.total() == 120
    # one city with 20 immune stages and unstable equilibrium: must be flagged
    p = np.array([[3.0]]), np.array([1.0]), np.array([0.1])
    for k in (1, 20):
        r = simulate(*p, np.array([0.01]), np.array([0.01]), k=k)
        print(f"control 2, {k} immune stage(s):", r)
        passed = passed and r["result"] == ("converged" if k == 1 else "not converged")
    if not passed:
        sys.exit("CONTROL FAILED")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "controls":
        controls()
    elif mode == "run":
        dist, m = sys.argv[2], int(sys.argv[3])
        with Pool() as pool:
            recs = pool.map(case, [(dist, k) for k in range(m)], chunksize=2)
        report(recs, dist, dict(distribution=dist, rates=DISTRIBUTIONS[dist]))
    else:  # parameters where point 4 proved that no weights exist
        jobs = []
        for n in (2, 3, 4):
            for dist in DISTRIBUTIONS:
                with open(f"results/p4_n{n}_{dist}.json") as f:
                    jobs += [r for r in json.load(f)["not_feasible"] if r["status"] == "infeasible"]
        with Pool() as pool:
            recs = pool.map(failure_case, list(enumerate(jobs)), chunksize=2)
        report(recs, "failures", dict(source="all infeasible cases of point 4"))

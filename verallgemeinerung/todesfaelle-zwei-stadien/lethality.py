"""Model C: how deadly must the first stage be, and how long the second one? For a fixed probability p to die of the disease in the first stage, all
other rates, F and the frequency are chosen by a global search so that the response of y/N becomes as large as
possible. Above 1: a large ring of equal cities infected by the second stage is unstable.
Times in units of the mean duration of the first stage: second stage at most L, immunity at least M."""
from multiprocessing import Pool

import numpy as np
from scipy.optimize import differential_evolution

import shares

shares.W = np.exp(np.linspace(-9, 9, 120))


def city(p, q):
    # first stage: rate 1 for everything except natural deaths; q: logs of mu, dl, ga, dy, F and logit of al/(al+ka)
    mu, dl, ga, dy, F = np.exp(q[:5])
    ill = 1 / (1 + np.exp(-q[5]))
    return dict(mu=mu, nu=0.0, dl=dl, al=(1 - p) * ill, ka=(1 - p) * (1 - ill), ga=ga, da=p, dy=dy, eta=0.0), F


def value(q, p):
    c, F = city(p, q)
    return -shares.response(c, F, "C")[2].max()


def one(args):
    p, L, M = args
    box = [(-12, 0), (-9, -np.log(M)), (-np.log(L), 4), (-14, 2), (-7, 7), (-9, 9)]
    few = box[:5] + [(-9, -2)]  # few reach the second stage; without it the search often stops at the trivial limit 1
    runs = [differential_evolution(value, B, args=(p,), seed=s, popsize=15, maxiter=200, tol=1e-9)
            for B, s in ((box, 1), (few, 2), (few, 3))]
    r = min(runs, key=lambda r: r.fun)
    return p, L, M, -r.fun, city(p, r.x)


if __name__ == "__main__":
    with Pool() as pool:
        for p, L, M, v, (c, F) in pool.imap(one, [(p, L, M) for M in (1, 10) for L in (10, 100, 1000)
                                               for p in (0.005, 0.02, 0.1, 0.2, 0.5, 0.7, 0.97)]):
            print(f"p {p}, second stage <= {L}, immunity >= {M}: largest response of y/N {v:.6f}", {k: float(f"{x:.3g}") for k, x in c.items()}, f"F {F:.3g}")

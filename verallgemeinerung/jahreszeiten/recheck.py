"""Cases raised by the independent review (pruefungen/pr-186.md), recomputed with model.py."""
from collections import Counter
import numpy as np
from joblib import Parallel, delayed
from model import *


def run(L, D, R, e, share=0.0, m=48, trans=3000, seed=5):
    g, d = 365 / L, 1 / D
    o = many(starts(m, seed), np.tile([R, g, d, e, share * d * (R - 1), 0], (m, 1)),
             np.full(m, steps(R, g, e)), trans, 1e-6)
    return dict(sorted(Counter(o[:, 0].astype(int).tolist()).items()))


def pair(c, q, P, e, near=False, trans=1500):
    L, D, R = np.array(P).T
    g, m = 365 / L, len(L)
    o = np.zeros(m)
    W = (1 - c) * np.eye(m) + c * (np.ones((m, m)) - np.eye(m)) / (m - 1)
    if near:  # near the five-year rhythm of check.py, both cities almost in step
        r = np.random.default_rng(q)
        s = np.column_stack([np.exp(-9.24024510) * (1 + 0.01 * r.uniform(-1, 1, m)), o, 0.26427480 * (1 + 0.01 * r.uniform(-1, 1, m))])
    else:
        st = np.array([starts(1, 1000 * q + j)[0] for j in range(m)])
        s = np.column_stack([st[:, 0], o, st[:, 1]])
    return net_settle(s.ravel(), e + o, o, W * (R * g)[:, None], 0 * W, o, g, g, 1 / D, o, o, 1500, trans, 1e-6)[0]


if __name__ == "__main__":
    print("starts per period in years (0 = none up to 24)")
    print("1. influenza-like, 4.8 days, 5 years, R0 = 2, +-10 %, by vaccination share of the eradicating rate")
    for v in (0.6, 0.65, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95):
        print(f"   {v}: {run(4.8, 5, 2, 0.1, v)}")
    print("2. start dependence below T0 = 1.75: days, years, R0, season")
    for x in ((4.09, 1.593, 2.207, 0.3), (4.8, 3.5, 2, 0.05), (4.8, 5, 2, 0.03), (4.8, 10, 3, 0.03)):
        print(f"   {x}: {run(*x)}")
    print("3. two different cities, 48 % from the other one, +-30 %")
    P = ((7.3, 1.2, 3.3), (9.4, 11, 1.45))
    print("   alone:", run(*P[0], 0.3), run(*P[1], 0.3))
    print("   coupled:", dict(sorted(Counter(Parallel(4)(delayed(pair)(0.48, q, P, 0.3) for q in range(48))).items())))
    print("4. main example (4.8 days, 10 years, R0 = 1.3) by season")
    for e in (0.03, 0.04, 0.05, 0.06, 0.07, 0.08, 0.1, 0.12, 0.14, 0.16, 0.18, 0.2):
        print(f"   +-{100 * e:.0f} %: {run(4.8, 10, 1.3, e, m=96)}")
    print("5. RSV-like, R0 = 1.2 and 2.1: smallest season in steps of 2 % with other than yearly rhythms (up to 50 %)")
    for R in (1.2, 2.1):
        for L in (4.5, 7.5, 10):
            for D in (0.5, 0.75, 1):
                f = next((e for e in np.arange(0.02, 0.501, 0.02) if set(run(L, D, R, e, m=12, trans=1500)) != {1}), None)
                print(f"   R0 {R}, {L} days, {D} years: {f if f is None else round(f, 2)}")
    print("6. cases without multi-year rhythm up to 50 %: seasons 60 ... 100 %, 32 starts")
    for x in ((7, .75, 3), (7, .75, 5), (7, .75, 8.2), (7, 1.5, 3), (7, 1.5, 5), (7, 1.5, 8.2), (7, 3.2, 5), (7, 3.2, 8.2),
              (10, .5, 1.5), (10, .5, 3), (10, .5, 5), (10, 1, 3), (10, 1, 5), (7, .75, 2), (7, .75, 3), (7, 1, 3)):
        print(f"   {x}: {sorted(set().union(*(run(*x, e, m=32, trans=1500) for e in (.6, .7, .8, .9, 1.0))))}")
    print("7. two equal cities near the five-year rhythm (1 % apart), +-5 %, 16 starts")
    for c in (1e-3, 1e-4):
        k = Parallel(4)(delayed(pair)(c, q, ((4.8, 10, 1.3),) * 2, 0.05, True) for q in range(16))
        print(f"   share from elsewhere {c}: {dict(Counter(k))}")

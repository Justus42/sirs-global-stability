"""Smallest eps with more than one long-term rhythm, for parameter sets close to real
diseases, by following every multi-year rhythm downwards in eps.
usage: threshold.py GROUP   (0..3, so that the groups can run in parallel)
Columns: eps_loc (yearly rhythm unstable), then for each multi-year rhythm found the
smallest eps at which it was still reached, with peak and trough of y there."""
import sys
import numpy as np
from model import *

CASES = [("Covid-like", 7, D, R) for D in (0.75, 1.5, 3.2) for R in (3, 5, 8.2)] + \
        [("influenza-like", 4.8, D, R) for D in (3.5, 5, 7, 10) for R in (1.3, 1.6, 2, 3)] + \
        [("RSV-like", 10, D, R) for D in (0.5, 1) for R in (1.5, 3, 5)] + \
        [("seasonal-coronavirus-like", 7, D, R) for D in (0.75, 1, 2) for R in (1.5, 2, 3)]
EPS = [0.01, 0.02, 0.03, 0.05, 0.07, 0.1, 0.14, 0.2, 0.27, 0.35, 0.5]
M = 24


def follow(k, y, z, R, g, d, e, nu, tol=1e-6):
    """Lower eps in steps of 3 % while the k-year rhythm persists."""
    last = None
    while e > 1e-4:
        r = settle(y, z, R, g, d, e, nu, 0.0, steps(R, g, e), 3000, tol)
        if r[0] != k:
            break
        last = (e, r[1], r[2])
        y, z = r[4], r[5]
        e *= 0.97
    return last


def analyse(R, g, d, nu=0.0, eps=EPS, m=M):
    from scan_local import local
    el = local(R, g, d, nu)
    P, S, N = [], [], []
    for e in eps:
        S.append(starts(m, 11))
        P.append(np.tile([R, g, d, e, nu, 0.0], (m, 1)))
        N += [steps(R, g, e)] * m
    o = many(np.vstack(S), np.vstack(P), np.array(N), 2500, 1e-6).reshape(len(eps), m, 6)
    k = o[:, :, 0].astype(int)
    first = {}
    for i, e in enumerate(eps):
        for j in range(m):
            if k[i, j] not in first and k[i, j] > 1:
                first[k[i, j]] = follow(k[i, j], o[i, j, 4], o[i, j, 5], R, g, d, e, nu)
    irregular = next((e for i, e in enumerate(eps) if (k[i] == 0).any()), None)
    return el, first, irregular, k


if __name__ == "__main__":
    G = int(sys.argv[1])
    for name, L, D, R in CASES[G::4]:
        el, first, irr, k = analyse(R, 365 / L, 1 / D)
        s = "; ".join(f"{q} y from {v[0]:.4f} (peak {v[1]:.1e}, trough {v[2]:.0e})"
                      for q, v in sorted(first.items()) if v)
        lo = min([v[0] for v in first.values() if v] + [el])
        print(f"{name:26} L={L:4} D={D:5} R0={R:4} | eps_loc {el:5.2f} | smallest {lo:.4f} | {s}"
              f" | irregular from {irr}", flush=True)

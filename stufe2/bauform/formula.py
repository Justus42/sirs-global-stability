"""The explicit weights of SATZ.md on all known exceptions and on the example of ZIEL.md, point 4.

Attack with the search of adversary.py and a second one (scipy differential evolution on V' divided
by the length of the feature vector). Control: the same weights with y_i* in the entropy term
replaced by 5 y_i* + 0.2 must be refuted somewhere. Usage: formula.py [every k-th case for the second search]
"""
import sys
from multiprocessing import Pool

import numpy as np
from scipy.optimize import differential_evolution

from adversary import attack, clip, decode, unit
from exceptions import cases
from family import System, family
from search import ZIEL, local_cut

FAM = "logx+logy+entz"  # order: Gx1 Gx2 Gy1 Gy2 Ez1 Ez2


def weights(S, wrong=False):
    c = np.array([S.W[1, 0] * S.x[1] * S.y[0], S.W[0, 1] * S.x[0] * S.y[1]])
    b = 5 * S.y + .2 if wrong else S.y
    w = np.r_[c, c, c * b]
    return w / S.scale / np.max(w / S.scale)


def run(a):
    (dist, k, W, g, d), second = a
    S = System(W, g, d, family(FAM))
    out = []
    for wrong in (False, True):
        w = weights(S, wrong)
        _, val = attack(S, w, np.random.default_rng(k), m=30000, top=140, rounds=40)
        out.append(max(val.max(), unit(local_cut(S, w)[1][None])[0] @ w))
    w, de = weights(S), None
    if second:
        f = lambda q: -(unit(S.phi(*decode(clip(q.T.copy())))) @ w)
        r = differential_evolution(f, [(-40, 0)] * 2 + [(-30, 30)] * 2, seed=k, popsize=30, maxiter=150,
                                   vectorized=True, updating="deferred", tol=0, polish=False)
        de = -r.fun
    return dist, k, out[0], out[1], de


if __name__ == "__main__":
    step = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    C = [("ZIEL", 0) + ZIEL] + cases()
    with Pool(4) as p:
        R = p.map(run, [(c, i % step == 0) for i, c in enumerate(C)], chunksize=4)
    print(f"{len(R)} systems, explicit weights: V' > 0 found in {sum(r[2] >= 0 for r in R)}, "
          f"largest normalised V' {max(r[2] for r in R):.2e}")
    de = [r[4] for r in R if r[4] is not None]
    print(f"second search on {len(de)} of them: V' > 0 found in {sum(v >= 0 for v in de)}, largest {max(de):.2e}")
    print(f"control, wrong weights: V' > 0 found in {sum(r[3] > 0 for r in R)}")

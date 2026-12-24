"""One city, no vaccination.  usage: scan.py DAYS
For each R0 and mean protection D (years): eps_loc = smallest eps at which the yearly
rhythm loses stability (multiplier of the year map, eps in steps of 0.01 up to 1), and
the periods reached from 16 mixed starts at each eps of EPS."""
import sys
import numpy as np
from model import *
from scan_local import local

DAYS = float(sys.argv[1])
g = 365 / DAYS
RS = [1.3, 1.5, 2, 3, 5, 8]
DS = [0.25, 0.5, 1, 2, 3, 5, 10, 20, 40]
EPS = [0.02, 0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.7, 1.0]
M = 16


if __name__ == "__main__":
    print(f"infectious {DAYS} days, starts per point {M}")
    print("  R0     D | eps_loc | eps_any | periods in years found from the starts, by eps (0 = none up to 24)")
    for R in RS:
        for D in DS:
            d = 1 / D
            el = local(R, g, d)
            P, S, N = [], [], []
            for e in EPS:
                S.append(starts(M, 7))
                P.append(np.tile([R, g, d, e, 0.0, 0.0], (M, 1)))
                N += [steps(R, g, e)] * M
            o = many(np.vstack(S), np.vstack(P), np.array(N), 2000, 1e-6)
            k = o[:, 0].astype(int).reshape(len(EPS), M)
            sets = [sorted(set(q)) for q in k]
            anye = next((e for e, q in zip(EPS, sets) if q != [1]), np.inf)
            print(f"{R:4} {D:5} | {el:7.2f} | {anye:7} | " +
                  " ".join(f"{e}:{','.join(map(str, q))}" for e, q in zip(EPS, sets) if q != [1]), flush=True)

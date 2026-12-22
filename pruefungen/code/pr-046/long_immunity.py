"""Exact: instability also when immunity lasts much longer than the infection (SATZ.md section 6 speaks of similarly short immunity).
Chain, mu = 0, only stage 1 infectious.  Uses counterexample.py of this folder (Sturm chain, fractions)."""
from fractions import Fraction as F
import numpy as np
from counterexample import run

if __name__ == "__main__":
    for b, r, d in (([1100, 0, 0], [1000, 2, 2], F(1, 10)), ([11000, 0, 0], [10000, 2, 2], F(1, 100))):
        R0, p, k = run(b, r, d)
        assert k == (2, 0)
        print("beta", b, "rates", r, "delta", d, "R0", R0, "| mean infection", float(sum(1 / F(q) for q in r)), "mean immunity", 1 / d,
              "| (unstable, axis)", k, "| highest first", [str(c) for c in p[::-1]])
    for m in (2, 3):
        for tau in (3, 10, 30, 100):
            best = None
            for r1 in (300, 1000, 10000, 100000, 10 ** 6):
                for R in (F(101, 100), F(11, 10), F(3, 2), 2, 3, 5, 10, 30):
                    r = [F(r1)] + [F(m)] * m                      # late stages last 1 in total
                    R0, p, k = run([R * r1] + [0] * m, r, F(1, tau))
                    if k[0]:
                        ev = np.roots([float(c) for c in p[::-1]])
                        best = best or (r1, str(R), k, ev[ev.real.argmax()])
            print(f"{m} late stages, mean total 1, immunity mean {tau}: first unstable (r1, R0, (unstable, axis), float eigenvalue):", best, flush=True)

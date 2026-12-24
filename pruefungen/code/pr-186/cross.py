"""The report's own kernel (model.py of PR 186) on the points where this check disagrees with its wording."""
import sys
sys.path.insert(0, sys.argv[1])
import numpy as np
from collections import Counter
from model import *
def go(L, D, R, e, share=0.0, m=48, seed=3):
    g, d = 365 / L, 1 / D
    nu = share * d * (R - 1)
    o = many(starts(m, seed), np.tile([R, g, d, e, nu, 0.0], (m, 1)), np.full(m, steps(R, g, e)), 6000, 1e-6)
    return dict(sorted(Counter(o[:, 0].astype(int).tolist()).items()))
print("period: number of 48 starts (0 = none up to 24)")
for s in (0.6, 0.65, 0.7, 0.75, 0.8):
    print("influenza L 4.8 D 5 R0 2, eps 0.1, vaccination share", s, go(4.8, 5, 2, 0.1, s))
for q in ((4.8, 3.5, 2, 0.05), (4.8, 5, 2, 0.03), (4.8, 10, 3, 0.03), (3.49, 3.522, 2.226, 0.1), (4.09, 1.593, 2.207, 0.3)):
    print("L %.2f D %.3f R0 %.3f eps %.2f" % q, go(*q))

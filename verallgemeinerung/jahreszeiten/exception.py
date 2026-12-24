"""The one short-period exception of the survey, traced: L = 3.06, D = 0.670, R0 = 1.942."""
import numpy as np
from model import *

L, D, R = 3.06, 0.670, 1.942
g, d = 365 / L, 1 / D
print(f"natural period {TP / np.sqrt(g * d * (R - 1)):.3f} years")
for e in np.arange(0.1, 1.01, 0.05):
    o = many(starts(8, 4), np.tile([R, g, d, e, 0, 0], (8, 1)), np.full(8, steps(R, g, e)), 1500, 1e-6)
    print(f"  eps={e:.2f} periods {sorted(set(o[:, 0].astype(int).tolist()))} peak {100 * o[:, 1].max():.2f} %")

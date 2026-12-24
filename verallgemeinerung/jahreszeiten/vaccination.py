"""Effect of vaccinating susceptibles (rate nu, same loss of protection as after infection).
usage: vaccination.py CASE.  share = nu / nu_out, nu_out = d (R0 - 1) eradicates without season.
mean/peak/trough: range over all starts, eps = 0.1 and 0.2."""
import sys
import numpy as np
from model import *
from threshold import analyse

CASES = [("Covid-like", 7, 1.5, 5), ("Covid-like", 7, 0.75, 3), ("influenza-like", 4.8, 5, 2),
         ("seasonal-coronavirus-like", 7, 1, 2)]
name, L, D, R = CASES[int(sys.argv[1])]
g, d = 365 / L, 1 / D
EPS = [0.02, 0.05, 0.1, 0.2, 0.35, 0.5]
print(f"{name}: infectious {L} days, protection {D} years, R0 = {R}; eradication needs "
      f"{100 * d * (R - 1) / R:.0f} doses per 100 people and year (to susceptibles)")
for s in (0, 0.2, 0.4, 0.6, 0.8, 0.9):
    nu = s * d * (R - 1)
    y0, _ = equilibrium(R, g, d, nu)
    T0 = TP / np.sqrt(R * g * y0 * (g + d))
    el, first, irr, k = analyse(R, g, d, nu, EPS, 12)
    lo = min([v[0] for v in first.values() if v] + [el])
    t = ""
    for e in (0.1, 0.2):
        S = starts(12, 5)
        o = many(S, np.tile([R, g, d, e, nu, 0], (12, 1)), np.full(12, steps(R, g, e)), 2500, 1e-6)
        q = sorted(set(o[:, 0].astype(int)))
        t += (f" || eps={e}: periods {q}, mean {100 * o[:, 3].min():.3f}-{100 * o[:, 3].max():.3f} %, "
              f"peak {100 * o[:, 1].min():.2f}-{100 * o[:, 1].max():.2f} %, trough {o[:, 2].min():.0e}")
    print(f"share {s:3} T0={T0:5.2f} y* = {100 * y0:.3f} % eps_loc {el:5.2f} smallest {lo:7.4f} irregular {irr}" + t, flush=True)

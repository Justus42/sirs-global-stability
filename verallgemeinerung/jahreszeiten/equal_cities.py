"""Do two rhythms survive in a network?  Equal influenza-like cities (the case of check.py),
once with one infectious stage (SIRS) and once with two stages (SAIRS), 40 mixed starts each.
Every city starts from its own random state, so cities begin out of step."""
import numpy as np
from collections import Counter
from joblib import Parallel, delayed
from model import *

D, R, e = 10, 1.3, 0.05
STARTS = 40


def job(m, c, two, q, R=R, e=e):
    o = np.ones(m)
    W = (1 - c) * np.eye(m) + c * (np.ones((m, m)) - np.eye(m)) / max(m - 1, 1) if m > 1 else np.eye(1)
    if two:  # 1.5 days without symptoms, half of them recover, the rest stay infectious for 6.6 days
        al, ka, ga = 365 / 3 * o, 365 / 3 * o, 365 / 6.6 * o
    else:    # 4.8 days, no second stage
        al, ka, ga = 0 * o, 365 / 4.8 * o, 365 / 4.8 * o
    A = R * 365 / 4.8 * W
    st = np.array([starts(1, 1000 * q + j)[0] for j in range(m)])
    s = np.column_stack([st[:, 0], 0 * o, st[:, 1]]).ravel()
    n = 1500 if two else 1000
    k, s, _ = net_settle(s, e * o, 0 * o, A, A if two else 0 * A, al, ka, ga, o / D, 0 * o, 0 * o, n, 1500, 1e-6)
    x = np.log(s[0::3] + s[1::3])
    return k, np.ptp(x) < 1e-2


cases = [(m, c, two) for two in (0, 1) for m, c in ((1, 0), (2, 0.001), (2, 0.01), (2, 0.1), (4, 0.01), (4, 0.1))]
res = Parallel(4)(delayed(job)(*x, q) for x in cases for q in range(STARTS))
print("influenza-like: 4.8 days, protection 10 years, R0 = 1.3, season +-5 %")
for i, (m, c, two) in enumerate(cases):
    w = res[i * STARTS:(i + 1) * STARTS]
    print(f"{'SAIRS' if two else 'SIRS '} {m} cities, share from elsewhere {c:5}: starts per period "
          f"{dict(sorted(Counter(a for a, _ in w).items()))}, cities in step in {sum(b for _, b in w)} of {STARTS}")

print("\none SAIRS city, 24 starts: starts per period (0 = none up to 24 years)")
grid = [(R_, e_) for R_ in (1.3, 1.6, 2) for e_ in (0.05, 0.1, 0.2, 0.3)]
res = Parallel(4)(delayed(job)(1, 0, 1, q, R_, e_) for R_, e_ in grid for q in range(24))
for i, (R_, e_) in enumerate(grid):
    print(f"R0 = {R_}, season +-{100 * e_:.0f} %: {dict(sorted(Counter(a for a, _ in res[i * 24:(i + 1) * 24]).items()))}")

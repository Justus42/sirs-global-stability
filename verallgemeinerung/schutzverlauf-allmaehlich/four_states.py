"""Two fully protected phases (rates a, b; infection and recovery), one partly susceptible (sigma, rate d), then fully susceptible.
From the mean protection curve (pressure F -> 0): stable for every infectivity needs sigma >= d/(a+b+d). Is that enough for every F?"""
import numpy as np, sys, warnings; warnings.filterwarnings('ignore')
from chain_local import gain
from star_chain import search
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 3)


def margin(r, s, big=60):
    d = r[-1]; T = sum(1/np.array(r))
    return min((1-gain(r[0], s, r[1:], F, w), F, w) for F in np.logspace(-2.5, 3, 20)/T for w in np.logspace(-1, 3.5, 34)/T)


if sys.argv[1] == 'local':
    lo = []; hi = []
    for _ in range(40):
        r = 10**rng.uniform(-1, 1, 3); st = r[2]/r.sum()
        hi.append((margin(r, [0, st])[0], st)); lo.append((margin(r, [0, .7*st])[0], st))
    print('at the threshold: smallest margin', min(hi)); print('30% below: unstable in', sum(m[0] < 0 for m in lo), 'of 40, least negative', max(lo))
else:
    for _ in range(4):
        r = 10**rng.uniform(-.7, .7, 3); st = r[2]/r.sum()
        print('rates', r.round(2), 'threshold', round(st, 3), ' (*) at threshold:', search(np.array([*r, 0]), np.array([0, 0, st, 1.]), 2, 8, 1, 30),
              ' at 0.3*threshold:', search(np.array([*r, 0]), np.array([0, 0, .3*st, 1.]), 2, 8, 1, 30), flush=True)

"""Checks U' <= h(1/s)+(1-1/s)D+h(j/e) for single cities, from the original rates.   usage: city.py seed cities [term left out]"""
import sys, warnings
import numpy as np
from storage import random_city, bound, storage, h
from states import reachable
warnings.filterwarnings('ignore')
rng = np.random.default_rng(int(sys.argv[1]))
off = tuple(sys.argv[3:])
tot = {}
for n in range(int(sys.argv[2])):
    kind = ('I', 'II')[n % 2]
    c = random_city(rng, kind, wide=3 if n % 4 < 2 else 5)
    st = reachable(c, rng, 60)
    eq = c['eq']
    near = eq + (st - eq) * np.exp(-rng.uniform(0, 7, len(st)))[:, None]      # still reachable: the set is convex
    st = np.concatenate([st, near])
    s, e = st[:, 0] / eq[0], st[:, 1] / eq[1]
    if kind == 'I':
        eps = c['eps']
        vp = np.where(rng.random(len(st)) < .5, 1., np.exp(-rng.uniform(0, 5, len(st)))) * .99 * np.minimum(1, s / (1 + eps))
    else:
        vp = None
    t = tot.setdefault(kind, dict(states=0, order=0, defect=0., margin=9., worst=9., viol=0, frozen=0, umin=9., diff=[], nu=0))
    t['order'] += not c['order']
    t['defect'] = max(t['defect'], c['defect'])
    for f in ('worst', 'rand', 'rand'):
        J = (s * e if kind == 'I' else e) if f == 'worst' else e * np.exp(rng.normal(0, 1, len(st)))
        U, dU, marg, fr = storage(c, st, J, vp, off)
        B = bound(c, st, J)
        size = 1 + abs(dU) + J + J / s + abs(B) + 1 / s
        v = (B - dU) / size
        t['states'] += len(v); t['worst'] = min(t['worst'], v.min()); t['viol'] += int((v < -1e-9).sum())
        t['frozen'] += int(fr.sum()); t['nu'] += len(v) * (c['nu'] > 0)
        low = U if kind == 'II' else U + c['l'] * h(s) + h(e) / c['r']
        t['umin'] = min(t['umin'], (low / (1 + abs(U) + c['l'] * h(s))).min())
    t['margin'] = min(t['margin'], marg.min())
    if n < 200:         # derivative formula against a finite difference
        sd = st @ c['A'].T + J[:, None] * c['b']; sd[:, 0] += c['Lam']
        dt = 1e-6 * np.min(st / (abs(sd) + 1e-300), axis=1)
        up, lo = (storage(c, st + q * dt[:, None] * sd, J, vp, off)[0] for q in (1, -1))
        t['diff'].append(np.median(abs((up - lo) / (2 * dt) - dU) / (1 + abs(dU))))
for k, t in tot.items():
    print(k, 'left out:', off or '-', '| states', t['states'], 'with vaccination', t['nu'], 'frozen part', t['frozen'],
          '| violations', t['viol'], 'smallest value %.1e' % t['worst'], '| wrong root order', t['order'], 'filter defect %.0e' % t['defect'],
          '| smallest positivity margin %.1e' % t['margin'], 'lower bound of U %.1e' % t['umin'], '| derivative error %.0e' % np.max(t['diff']))

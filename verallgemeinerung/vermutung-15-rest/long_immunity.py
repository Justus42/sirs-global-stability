"""Simulation search for a counterexample when immunity lasts long, outside both theorems (hint only, no proof).

Uses the model, starts and test of ../vermutung-15/counterexample_search.py.  delta is e^-7 to e^-2, the other rates
e^-3 to e^3, and rates covered by condition (B) are skipped.  Every other set is the most weakly damped of 100.
Control: waning in 12 steps, delta e^-4 to e^-2 (longer immunity makes the waves too slow to simulate in time).  Usage: python3 long_immunity.py SEED SECONDS
"""
import os
import sys

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(1, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'vermutung-15'))
import counterexample_search as cs  # noqa: E402
from theorem import covered, gap    # noqa: E402  (the one in this folder)

rng = cs.rng


def draw(which, n):
    while True:
        al, ka, ga, nu = np.exp(rng.uniform(-3, 3, 4))
        de, mu = np.exp(rng.uniform(-7 if which else -4, -2)), rng.integers(2) * np.exp(rng.uniform(-9, -5))
        nu = nu * np.exp(rng.uniform(-5, 0)) if which == 2 else 0 if which == 0 else nu
        if which == 2:
            ga = de * rng.random() * 1.5
        rates = al, ka, ga, de, mu, nu
        if which and (gap(rates) != which or covered(rates)):
            continue
        q, xs = 1 - rng.random() ** 2, 1 - 10 ** rng.uniform(-2.5, -.05)
        X0 = (mu + de) / (mu + nu + de)
        r, g = al + ka + mu, ga + mu
        k = *rates, (1 - q) * r / (xs * X0), q * r * g / (al * xs * X0)
        e = cs.equilibrium(k, n)
        if e.min() > 1e-9:
            w = e.copy()
            w[1:3] = np.log(e[1:3])
            ev = cs.spectrum(k, n, w)
            ev = np.delete(ev, np.argmin(np.abs(ev + mu)))
            return k, w, ev, np.max(ev.real / np.abs(ev))


if __name__ == '__main__':
    cs.draw = draw
    for name, which, n in (('gap 1', 1, 1), ('gap 2', 2, 1), ('control, 12 waning steps', 0, 12)):
        print(name)
        cs.run(which, n, float(sys.argv[2]) / 3)

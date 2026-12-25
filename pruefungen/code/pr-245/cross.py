"""The counterexample to theorem 2 without its condition, by the general grid program (city.py) instead of the closed form; and a simulation."""
import numpy as np
from city import City, Curve
P = lambda a: .7 * np.exp(-a / 2) + .3 * np.exp(-a / 260); D = 1 / 79.4
for n in (4000, 16000, 64000):
    print(n, *[f"cv={cv}: {100*City(Curve(func=P), cv, False, 2, n=n).eq_doses(D)['y']:.4f} %" for cv in (0, .1, .5, 1)])

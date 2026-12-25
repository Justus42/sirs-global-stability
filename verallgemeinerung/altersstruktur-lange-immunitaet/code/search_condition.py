"""Floating point search in the usual SIRS model: can the steady state be unstable although H = h*pi never
rises with age (susceptibility arbitrary)?  Local searches from random starts, maximising Re z / Im z.
Usage: search_condition.py SEED (falling|free).  'free' (H arbitrary) is the positive control."""
import sys
import time
import warnings
import numpy as np
from scipy.optimize import minimize
from steps import eigenvalue, char, r0

warnings.simplefilter("ignore")
rng, mode, n, om = np.random.default_rng(int(sys.argv[1])), sys.argv[2], 5, 40.


def unpack(x):
    d = np.exp(x[:n]); d *= om / d.sum()
    lam = np.exp(np.clip(x[n:2 * n], -8, 3))
    H = (np.exp(-np.cumsum(np.abs(x[2 * n:3 * n]))) if mode == "falling"
         else np.exp(np.clip(x[2 * n:3 * n], -5, 5)))
    g, w = np.exp(np.clip(x[3 * n], -1, 4)), np.exp(np.clip(x[3 * n + 1], -6, 1))
    return d, lam, [g] * n, [w] * n, H


def leading(x):
    a = unpack(x)
    ys = np.geomspace(.05, 8, 40)
    best = None
    for k in np.argsort([abs(char(1j * y, *a)) for y in ys])[:3]:
        z, ok = eigenvalue(1j * ys[k], *a)
        if ok and abs(char(z, *a)) < 1e-8 and abs(z.imag) > 1e-3 and (best is None or z.real > best.real):
            best = z
    return best


def cost(x):
    z = leading(x)
    return 9. if z is None else -z.real / (abs(z.imag) + .01)


t0, res = time.time(), []
while time.time() - t0 < 50:
    x = rng.normal(size=3 * n + 2) * 1.5
    x[n:2 * n] -= 2
    x[3 * n], x[3 * n + 1] = rng.uniform(0, 3.5), rng.uniform(-5, 0)
    r = minimize(cost, x, method="Nelder-Mead", options=dict(maxfev=250))
    res.append((-r.fun, r.x))
res.sort(key=lambda t: -t[0])
print(f"H {mode}, seed {sys.argv[1]}: {len(res)} searches, largest Re z/Im z:", *(f"{q[0]:.4f}" for q in res[:4]))

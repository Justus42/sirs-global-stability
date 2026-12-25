"""Own search for a counterexample to condition 2 in the usual SIRS: H = e^{kap a} * (non-increasing steps), kap = 2w or 0,
susceptibility arbitrary.  Mode 'free' (H arbitrary) is the positive control.  Usage: condition2.py seed flat|grow|free seconds"""
import sys, time, warnings
from core import *
import core
from scipy.optimize import minimize
warnings.simplefilter("ignore")
seed, mode, sec = int(sys.argv[1]), sys.argv[2], float(sys.argv[3])
rng, n = np.random.default_rng(seed), 5
base = core._mats


def un(x):
    d = np.exp(np.clip(x[:n], -3, 3)); d = np.append(d, max(75 - d.sum(), 5))
    y = x[2 * n + 1:3 * n + 2]
    H = np.exp(np.clip(y, -3, 3)) if mode == "free" else np.exp(-np.cumsum(np.abs(y)))
    return d, np.exp(np.clip(x[n:2 * n + 1], -6, 3)), np.exp(np.clip(x[3 * n + 2], 2.5, 4.8)), np.exp(np.clip(x[3 * n + 3], -4, 1)), H


def mats(z, d, lam, g, w, H, usual):      # e^{-kap a} int e^{kap s} H j ds : common factor cancels in char
    M = base(z, d, lam, g, w, H, usual)
    if mode == "grow":
        M[:, 5, 5] = M[:, 6, 6] = -2 * w
    return M


core._mats = mats


def lead(x):
    a = un(x); ys = np.geomspace(.2, 15, 18); c = [abs(char(1j * y, *a)) for y in ys]; b = None
    for k in np.argsort(c)[:2]:
        z = newton(1j * ys[k], *a, it=15)
        if z is not None and abs(z.imag) > .05 and (b is None or z.real > b.real):
            b = z
    return b


def cost(x):
    z = lead(x)
    return 5. if z is None else -z.real / abs(z.imag)


t, R = time.time(), []
while time.time() - t < sec:
    x = rng.normal(size=3 * n + 4); x[n:2 * n + 1] = x[n:2 * n + 1] * 1.5 - 1.5
    x[3 * n + 2], x[3 * n + 3] = rng.uniform(2.6, 4.8), rng.uniform(-4, 0)
    r = minimize(cost, x, method="Nelder-Mead", options=dict(maxfev=200)); R.append((-r.fun, r.x))
R.sort(key=lambda q: -q[0])
print(f"H {mode}, seed {seed}: {len(R)} searches, largest Re z / Im z: " + " ".join(f"{q[0]:.4f}" for q in R[:4]))

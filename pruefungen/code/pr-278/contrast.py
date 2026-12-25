"""Own search: smallest age contrast K for which the steady state is unstable (usual SIRS, g = 52, life span 75).
b and H range over [1, K] on n steps.  Maximises Re z of a tracked eigenvalue of the full model.
Usage: contrast.py n years_of_protection K seconds seed"""
import sys, time
from core import *
from scipy.optimize import minimize
n, T, K, sec, seed = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
rng, w = np.random.default_rng(seed), 1 / T
sig = lambda x: 1 / (1 + np.exp(-np.clip(x, -30, 30)))


def un(x):
    d = np.exp(np.clip(x[:n - 1], -5, 3)); d = np.append(d, max(75 - d.sum(), 1.))
    return d, np.exp(np.clip(x[3 * n - 1], -9, 2)) * K ** sig(x[n - 1:2 * n - 1]), 52., w, K ** sig(x[2 * n - 1:3 * n - 1])


def track(x, z):
    r = newton(z, *un(x), it=12)
    return r if r is not None and abs(r.imag) > .3 else None


best, t0, starts = None, time.time(), 0
while time.time() - t0 < sec:
    x = np.concatenate([np.log(1.8 * T ** .5 / 3.2) + rng.normal(size=n - 1) * .5, rng.normal(size=2 * n) * 3,
                        [np.log(w * .3) + rng.normal() * .5]])
    x[2 * n - 2] = x[3 * n - 2] = -4
    zs = [q for q in (track(x, 1j * y) for y in np.linspace(1, 7, 7)) if q is not None]
    if not zs:
        continue
    starts += 1
    st = {"z": max(zs, key=lambda q: q.real)}
    def cost(v):
        z = track(v, st["z"])
        if z is None:
            return 3.
        if z.real > st["z"].real:
            st["z"] = z
        return -z.real
    for _ in range(3):
        r = minimize(cost, x, method="Nelder-Mead", options=dict(maxfev=350, adaptive=True, initial_simplex=None)); x = r.x
        if time.time() - t0 > sec:
            break
    if best is None or -r.fun > best[0]:
        best = (-r.fun, x, st["z"])
a = un(best[1]); z = newton(best[2], *a)
np.set_printoptions(precision=3, suppress=True, linewidth=160)
print(f"n={n} T={T:g} K={K:g} starts={starts} z={z:.4f} R0={r0(*a):.2f} count={count(*a)[0]} d={a[0]} b={a[1]/a[1].min()} H={a[4]}")

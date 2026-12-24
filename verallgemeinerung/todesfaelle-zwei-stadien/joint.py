"""The same question as storage.py, but the pressure phi, the rates, the force of infection F and the period are
changed together so that the ratio  R = mean h(e) / mean h(phi)  becomes as large as possible. R > 1 means C < 0.
R -> 1 is always possible in the trivial limit F -> 0, slow phi. Runs from many random starts, all rates and 1/T within
a factor exp(+-BOX) of 1."""
import sys
from multiprocessing import Pool

import numpy as np
from scipy.optimize import minimize

from model import KEYS, city_G
from storage import City, h

BOX = 5.0
N = 128


def rates(p, kind):
    c = dict(zip(KEYS, np.exp(p[:9])))
    if kind != "immune":
        c["eta"] = 0.0
    if kind == "none":
        c["da"] = c["dy"] = 0.0
    if kind == "control":
        t = -0.999 * c["mu"]
        c["da"] = c["dy"] = c["eta"] = t
    F = np.exp(p[9]) / city_G(c, 0j).real
    return c, F, np.exp(p[10])


def value(p, u, kind, grad=False):
    """-ln R and, if wanted, its gradient in u"""
    c, F, T = rates(p, kind)
    m = City(c, F, T, N)
    j = np.exp(np.clip(u, -30, 30))
    s, e = m.states(j)
    if s.min() <= 1e-6 or e.min() <= 1e-200:
        return (50.0, np.zeros_like(u)) if grad else 50.0
    phi = j / s
    A, B = np.mean(h(phi)), np.mean(h(e))
    if A < 1e-3 or B <= 0:  # stay away from the equilibrium
        return (50.0, np.zeros_like(u)) if grad else 50.0
    f = np.log(A) - np.log(B)
    if not grad:
        return f
    ds = -j / s**2 + 1 / s
    dA = 1 / s - 1 / j - F * m.conv(np.conj(m.G), ds)
    dB = m.conv(np.conj(m.E), 1 - 1 / e)
    return f, (dA / A - dB / B) * j / N


def full(q, kind):
    p, u = q[:11], q[11:]
    f, gu = value(p, u, kind, True)
    gp = np.zeros(11)
    if f < 50:
        for k in range(11):
            d = np.zeros(11)
            d[k] = 1e-5
            a, b = value(p + d, u, kind), value(p - d, u, kind)
            gp[k] = (a - b) / 2e-5 if max(a, b) < 50 else 0
    return f, np.concatenate([gp, gu])


def one(args):
    kind, seed = args
    rng = np.random.default_rng([seed, 77])
    lo = np.array([-BOX] * 9 + [-2.0, -BOX])  # force of infection not small: F G(0) >= exp(-2)
    hi = np.array([BOX] * 9 + [6.0, BOX + 2])
    p = rng.uniform(lo, hi)
    c, F, T = rates(p, kind)
    t = np.arange(N) / N
    phi = np.where(t < rng.uniform(0.05, 0.95), 1.0, np.exp(-rng.uniform(1, 8))) * np.exp(rng.uniform(-1, 1))
    with np.errstate(all="ignore"):
        u = City(c, F, T, N).start(phi)
        if not np.isfinite(u).all() or value(p, u, kind) >= 50:
            return None
        r = minimize(full, np.concatenate([p, u]), args=(kind,), jac=True, method="L-BFGS-B",
                     bounds=list(zip(lo, hi)) + [(-30, 30)] * N, options={"maxiter": 600})
    return float(np.exp(-r.fun)), r.x[:11], float(np.ptp(r.x[11:]))


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    with Pool() as pool:
        for kind in ["none", "deaths", "immune", "control"]:
            res = [q for q in pool.map(one, [(kind, i) for i in range(n)], chunksize=4) if q]
            R = np.array([q[0] for q in res])
            k = int(np.argmax(R))
            c, F, T = rates(res[k][1], kind)
            print(f"{kind}: runs {len(res)}, R > 1 in {(R > 1 + 1e-6).sum()}, largest R {R[k]:.6f}")
            print("    at", {a: float(f"{b:.4g}") for a, b in c.items()}, "F %.4g T %.4g range of ln j %.3g" % (F, T, res[k][2]))

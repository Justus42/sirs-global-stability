"""Theorem 1: random curves with (B), exponential intervals: count of zeros with Re z > 0 must be 0. Control: sharp protection."""
import numpy as np
from multiprocessing import Pool
from scipy.stats import gamma as Gam
from city import City, Curve
def B_ok(P, T):
    x = np.concatenate([[0], np.geomspace(1e-5 * T, 1e3 * T, 40000)]); p = P(x); s = np.diff(p) / np.diff(x)
    w = np.geomspace(1e-3 / T, 1e3 / T, 1500)                     # exact transform of the piecewise linear curve
    v = np.array([(s * (np.cos(u * x[1:]) - np.cos(u * x[:-1]))).sum() / u**2 for u in w]); return (1 + v).min()
def job(i):
    rng = np.random.default_rng([3, i])
    T = 10**rng.uniform(0, 3); m = rng.integers(1, 4); w = rng.dirichlet(np.ones(m)); t = T * 10**rng.uniform(-1, 1, m); k = 10**rng.uniform(-.3, 1.2, m)
    P = lambda a: sum(wi * Gam.sf(a, ki, scale=ti / ki) for wi, ti, ki in zip(w, t, k)); T = w @ t
    R0 = 1 + 10**rng.uniform(-1, 1.3); M = T * 10**rng.uniform(-1, 1.5)
    c = City(Curve(func=P), 1, False, R0, n=5000); e = c.eq_interval(M)
    if e is None or e["y"] < 1e-6: return None
    z, j, h = c.unstable(e, full=True)
    if abs(z) > .1: c.n = 40000; z, j, h = c.unstable(e, full=True)          # doubtful or unstable: finer grid
    return B_ok(P, T), z, h, (T, R0, M)

if __name__ == "__main__":
    with Pool(4) as p: res = [r for r in p.map(job, range(400), chunksize=4) if r]
    for name, b in (("(B) holds", True), ("(B) fails (control)", False)):
        v = [r for r in res if (r[0] > 0) == b]
        print(f"{name}: {len(v)} equilibria, unstable {sum(round(r[1]) > 0 for r in v)}, count not a clear integer >= 0: {sum(abs(r[1]-round(r[1])) > .1 or round(r[1]) < 0 for r in v)}, smallest |H| on the axis {min(r[2] for r in v):.2g}")
        for r in v:
            if b and abs(r[1]) > .1: print("   ", r)

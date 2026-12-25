"""The systems of theorem3.py that are still stable at T = 3000: does the instability come later, and when? Zeros near the predicted places."""
import numpy as np
from multiprocessing import Pool
from scipy.stats import gamma as Gam
from city import City, Curve

def far(i):
    rng = np.random.default_rng([5, i])
    m = rng.integers(1, 4); w = rng.dirichlet(np.ones(m)); t = 10**rng.uniform(-.5, .5, m); k = 1 + 10**rng.uniform(-1, 1.3, m); t = t / (w @ t)
    grad = bool(i % 2); M = 10**rng.uniform(-.7, .7); f = lambda a: sum(wi * Gam.sf(a, ki, scale=ti / ki) for wi, ti, ki in zip(w, t, k))
    x = np.linspace(0, M, 4001); S0 = 1 - f(x).mean(); R0 = (1 / S0) * (1 + 10**rng.uniform(-1, .8)); out = []; QM = None
    for T in 10**np.arange(3.5, 6.6, .25):
        c = City(Curve(func=lambda a: f(a / T)), 0, grad, R0, n=30000); e = c.eq_interval(M * T, lo=1e-11)
        a, G, E, Q, iE, iQ = c.ints(e["F"], e["M"]); mm = e["M"]; w0 = np.sqrt(e["F"]); sig = 1 - c.P(a); QM = Q[-1]
        kap = (sig * Q).sum() / (sig * E).sum() if grad else 1.0
        W = lambda q: kap + Q[-1] * q / (1 - E[-1] * q); lo, hi = [w0 * mm * np.sqrt(W(q)) / 2 / np.pi for q in (.2, .8)]
        kk = np.arange(int(np.ceil(lo)), int(hi) + 1)[:3]
        if QM < .005 or w0 * mm > 3000: break
        if len(kk):
            v = (2 * np.pi * kk / w0 / mm)**2 - kap; q0 = v / (Q[-1] + E[-1] * v); z0 = -np.log(q0) / mm + 2j * np.pi * kk / mm
            r = c.roots(e, z0, it=8)
            if (r.real * mm > .02).any() and np.abs(r - z0).max() * mm < 1: return i, QM, T, w0 * mm, (r.real * mm).round(3), (z0.real * mm).round(3)
    return i, QM, None, w0 * mm

if __name__ == "__main__":
    from theorem3 import job, SC
    import theorem3
    theorem3.SC = (3000,)
    with Pool(4) as p:
        res = p.map(job, range(40), chunksize=1); st = [i for i, r in enumerate(res) if r[7][0] == 0]
        print(len(st), "systems stable at T = 3000. Columns: Q(M), first T (infectious periods) with a zero on the right, w0 M, Re z * M found, predicted")
        for r in p.map(far, st, chunksize=1): print("  ", *r, "" if r[2] else "Q(M) < 0.005: not followed, or none found")

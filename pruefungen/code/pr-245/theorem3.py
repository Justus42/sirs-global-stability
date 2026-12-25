"""Theorem 3: fixed interval, smooth curves, both readings. T/gamma^-1 grows, shape, M/T and R0 stay fixed."""
import numpy as np
from multiprocessing import Pool
from scipy.stats import gamma as Gam
from city import City, Curve
SC = (30, 100, 300, 1000, 3000)

def job(i):
    rng = np.random.default_rng([5, i])
    m = rng.integers(1, 4); w = rng.dirichlet(np.ones(m)); t = 10**rng.uniform(-.5, .5, m); k = 1 + 10**rng.uniform(-1, 1.3, m); t = t / (w @ t)
    grad = bool(i % 2); M = 10**rng.uniform(-.7, .7); f = lambda a: sum(wi * Gam.sf(a, ki, scale=ti / ki) for wi, ti, ki in zip(w, t, k))
    x = np.linspace(0, M, 4001); S0 = 1 - f(x).mean(); R0 = (1 / S0) * (1 + 10**rng.uniform(-1, .8)); row = []; err = []
    for T in SC:
        c = City(Curve(func=lambda a: f(a / T)), 0, grad, R0, n=3000); e = c.eq_interval(M * T, lo=1e-9)
        z, j, h = c.unstable(e, full=True)
        if z < -.5:                                             # a negative count is impossible: grid too coarse, repeat finer
            c.n = 30000; e = c.eq_interval(M * T, lo=1e-9); z, j, h = c.unstable(e, full=True); c.n = 3000; e = c.eq_interval(M * T, lo=1e-9)
        row.append(round(z))
        # predicted zeros: z = i w0 sqrt(W(q0)) + sigma0 with w0 M sqrt(W) = 2 pi k
        a, G, E, Q, iE, iQ = c.ints(e["F"], e["M"]); mm = e["M"]; w0 = np.sqrt(e["F"]); sig = 1 - c.P(a)
        kap = (sig * Q).sum() / (sig * E).sum() if grad else 1.0
        W = lambda q: kap + Q[-1] * q / (1 - E[-1] * q); lo, hi = w0 * mm * np.sqrt(W(.05)) / 2 / np.pi, w0 * mm * np.sqrt(W(.95)) / 2 / np.pi
        kk = np.arange(int(np.ceil(lo)), int(hi) + 1)
        if len(kk):
            v = (2 * np.pi * kk / w0 / mm)**2 - kap; q0 = v / (Q[-1] + E[-1] * v); z0 = -np.log(q0) / mm + 2j * np.pi * kk / mm
            r = c.roots(e, z0); err += [(T, abs(a - b) * mm, w0 * mm, a.real > 0, q) for a, b, q in zip(r, z0, q0)]
    return grad, R0, R0 * S0, M, e["F"] * T, Q[-1], E[-1], row, err

if __name__ == "__main__":
    with Pool(4) as p: res = p.map(job, range(40), chunksize=1)
    print("systems:", len(res), "| unstable equilibria:", {T: sum(r[7][j] > 0 for r in res) for j, T in enumerate(SC)})
    for T in SC:
        v = np.array([x[1:] for r in res for x in r[8] if x[0] == T], float).reshape(-1, 4); u = v[(v[:, 3] >= .4) & (v[:, 3] <= .6)]
        print(f"T={T}: {len(v)} predicted zeros with q0 in (.05,.95), median distance*M {np.median(v[:,0]):.3f}, times w0 M {np.median(v[:,0]*v[:,1]):.2f}, right of the axis {int(v[:,2].sum())}; with q0 in [.4,.6]: {len(u)}, right {int(u[:,2].sum())}")
    print("still stable at the largest T (gradual, R0, R0*S0, M/T, F*T, Q_M, E_M, zeros):")
    for r in res:
        if r[7][-1] == 0: print("  ", r[0], *[f"{x:.4g}" for x in r[1:7]], r[7])

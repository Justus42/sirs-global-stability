"""Own numerics for the kernel, minimised over M in closed form; extended precision; targeted corners, then local descent."""
import numpy as np, sys
from scipy.optimize import minimize
rng = np.random.default_rng(20261223)
LD = np.longdouble
def ker(lb, lz, ls, lm, var=None):          # logs of beta, zeta, s and lm = ln(M/s) >= 0
    b, z, s = np.exp(LD(lb)), np.exp(LD(lz)), np.exp(LD(ls)); M = s * np.exp(LD(lm))
    chi = np.where(z >= 1, np.exp(-LD(lz) / 2), 1 - LD(lz) / 2)
    if var == 'chi': chi = 1 + (chi - 1) * LD(0.5)
    q = np.maximum(1, b); d = 1 + b
    B = s - M + b * z
    if var == 'q': q = np.sqrt(q)
    T = [z / s - z + ls, (1 - chi**2) / q * B, (d / M - 1) * (B / q - z + 1)]
    return sum(T), sum(abs(x) for x in T) + abs(z / s) + 1e-300
def bestM(lb, lz, ls):
    b, z, s = np.exp(lb), np.exp(lz), np.exp(ls)
    chi = np.where(z >= 1, np.exp(-lz / 2), 1 - lz / 2)
    e = np.where(b <= 1, s + 1 - (1 - b) * z, s + b)
    return np.maximum(0, 0.5 * np.log(np.maximum((1 + b) * e, 1e-300)) - np.log(chi) - ls)
def run(var, n, rounds):
    bad = tot = 0; worst = (9,)
    for k in range(rounds):
        L = [0.3, 2, 8, 25][k % 4]
        lb = rng.uniform(-L, L, n) * (rng.random(n) < .9)
        lz = rng.uniform(-L, min(L, 12), n); ls = rng.uniform(-L, L, n)
        mode = k // 4 % 3
        if mode == 1: ls = lz + rng.normal(0, .3, n)
        if mode == 2: ls = rng.normal(0, .3, n)
        lm = bestM(lb, lz, ls) if var is None else np.maximum(0, bestM(lb, lz, ls) + rng.normal(0, .3, n) * (rng.random(n) < .5))
        f, sc = ker(lb, lz, ls, lm, var)
        ok = np.isfinite(f); r = (f / sc)[ok]; tot += ok.sum(); bad += (r < -1e-15).sum()
        i = np.argmin(r)
        if r[i] < worst[0]: worst = (float(r[i]), *[float(a[ok][i]) for a in (lb, lz, ls)])
    print(f"kernel, variant {var}: {tot} states, violations {bad}, worst relative value and (ln beta, ln zeta, ln s): {worst}", flush=True)
run('chi', 400000, 12); run('q', 400000, 12); run(None, 1000000, 36)
# descent away from the equality point: minimise K / dist^2
def obj(v):
    lb, lz, ls = v
    if max(map(abs, v)) > 30: return 9.
    f, _ = ker(lb, lz, ls, float(bestM(*v)))
    r2 = (lz**2 + ls**2); 
    return float(f / (r2 / (1 + r2) + 1e-30))
res = []
for _ in range(400):
    v = rng.normal(size=3) * rng.choice([.5, 2, 6])
    o = minimize(obj, v, method='Nelder-Mead', options=dict(xatol=1e-6, fatol=1e-12, maxiter=1500)); res.append((o.fun, *o.x))
res.sort(); print("(extended precision; tiny negative values are rounding, see recheck.txt)  400 descents of kernel/dist^2, five lowest (value, ln beta, ln zeta, ln s):"); [print("  ", *(f"{a:.5g}" for a in r)) for r in res[:5]]
# exact minimiser over M?
lb, lz, ls = rng.uniform(-6, 6, (3, 200000)); f0 = ker(lb, lz, ls, bestM(lb, lz, ls))[0]
gap = min(float((ker(lb, lz, ls, np.maximum(0, bestM(lb, lz, ls) + dd))[0] - f0).min()) for dd in (-3, -.1, -.001, .001, .1, 3))
print("closed-form minimum over M is the minimum, smallest difference:", gap)

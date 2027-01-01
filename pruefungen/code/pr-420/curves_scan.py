"""Same inequality (U), many curves: the 340 parameter sets of certificate.py again, every curve refined by zooming
(extended precision), then a directed search for an empty interval.  Small gaps are recomputed with curves.py (50 digits)."""
import numpy as np
from scipy.optimize import minimize
import curves

L = np.longdouble


def bounds(s, c, rho, q, C, n=3000):
    s, c, rho, q, C = map(L, (s, c, rho, q, C))
    a, b = min(L(0), -q * s) - 50 * max(s, L(1)), L(0)          # p = exp(t); largest t with x + p <= 1
    for _ in range(90):
        m = (a + b) / 2; a, b = (m, b) if np.exp(min(q + m / s, L(50))) + np.exp(m) <= 1 else (a, m)
    top = a

    def val(u):                                                 # u = ln(top - t)
        t = top - np.exp(u); x = np.exp(q + t / s); p = np.exp(t); z = -np.expm1(np.logaddexp(q + t / s, t))
        z = np.maximum(z, 0); r = np.exp(t - q - t / s)
        M = r + 1 / s - c * z / (s * p); R = C * np.log((x + s * p) / rho) - (c * z - rho * r)
        return M, R / M
    out = []
    U = np.linspace(L(-32), L(6), n)
    for sign in (1, -1):
        g = U; best = np.inf
        for k in range(6):
            with np.errstate(all='ignore'): M, v = val(g)
            f = np.where((sign * M > 0) & np.isfinite(v), sign * v, np.inf); i = f.argmin(); best = min(best, f[i])
            if not np.isfinite(best): break
            lo, hi = g[max(i - 2, 0)], g[min(i + 2, len(g) - 1)]; g = np.linspace(lo, hi, 80)
        out.append(sign * best)
    return out[1], out[0]


def gaps(s, c, rho, dqs):
    x, p, k, C = curves.eq(*map(curves.mp.mpf, (s, c, rho))); qe = float(curves.mp.log(x) - curves.mp.log(p) / curves.mp.mpf(float(s)))
    for dq in dqs:
        lo, up = bounds(s, c, rho, qe + dq * max(1, .3 / s), float(C))
        yield (float((up - lo) / max(abs(up), abs(lo))) if np.isfinite(lo) and np.isfinite(up) else np.inf), dq, float(lo), float(up)


if __name__ == '__main__':
    dqs = np.concatenate([-np.logspace(-1.5, 2.3, 80), np.logspace(-1.5, 2.3, 80)]); tot = 0
    for part in (1, 2):
        rng = np.random.default_rng(part); best = (np.inf,); small = (np.inf,); empty = 0
        for _ in range(170):
            s, c, rho = rng.uniform(.005, .995), 10**rng.uniform(-3, 3), 1 / (1 + 10**rng.uniform(-2, 2.5))
            for g in gaps(s, c, rho, dqs):
                empty += g[0] <= 0; tot += 1
                if g[0] / min(1, g[1]**2) < best[0]: best = (g[0] / min(1, g[1]**2), *g, s, c, rho)
        print(f'part {part}: curves with empty interval {empty}; smallest relative gap / min(1,dq^2):', *['%.4g' % v for v in best], flush=True)
    print('curves', tot, '(relative gap, dq, lower, upper, sigma, c, rho)')
    rng = np.random.default_rng(7); res = []
    def obj(v):
        s, c, rho = 1 / (1 + np.exp(-v[0])), np.exp(v[1]), 1 / (1 + np.exp(-v[2]))
        if abs(v[0]) > 6 or abs(v[1]) > 9 or abs(v[2]) > 7 or abs(v[3]) > 30 or abs(v[3]) < .03: return 10.
        try: g = next(gaps(s, c, rho, [v[3]]))
        except Exception: return 10.
        return g[0] / min(1, v[3]**2) if np.isfinite(g[0]) else 10.
    for _ in range(24):
        v0 = [rng.uniform(-3, 3), rng.uniform(-6, 6), rng.uniform(-4, 4), rng.choice([-1, 1]) * 10**rng.uniform(-1, .7)]
        o = minimize(obj, v0, method='Nelder-Mead', options=dict(maxfev=500, xatol=1e-4, fatol=1e-9)); res.append((o.fun, *o.x))
    res.sort()
    print('directed search, 24 starts, smallest values (scaled gap, sigma, c, rho, dq) and 50-digit check of the relative gap:')
    for f, a, b, r, dq in res[:5]:
        s, c, rho = 1 / (1 + np.exp(-a)), np.exp(b), 1 / (1 + np.exp(-r))
        print('  %.4g  %.4g %.4g %.6g %.4g' % (f, s, c, rho, dq), ' check %.4g' % curves.worst(s, c, rho, [dq])[0][0], flush=True)

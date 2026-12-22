"""Attack on E >= 0 (one city, SATZ.md step 1), E taken from its definition, not from formulas (1), (2).

usage: python3 city_min.py {K|half|kappa|beyond} [seed]
  K       only condition (K) is assumed, weaker than assumption 2; all four open cases and closed cities
Controls, E < 0 must appear: half (w/2), kappa (kappa*1.5), beyond ((K) violated, weights as in case I)
Random search over rates, equilibrium and state, then a descent (Nelder-Mead) from the 60 lowest values of
E / (sum of |terms|).  Negative values are recomputed with 60 digits.  Floating point: a hint, not a proof."""
import sys
import numpy as np
import mpmath as mp
from scipy.optimize import minimize

mode = sys.argv[1]
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
mp.mp.dps = 60


def rel(v, closed, lib=np):
    """v = ln gamma, ln delta, ln nu, ln muS, ln muI, ln muR, logit(x*/x0), ln p, ln y/y*, ln u;  returns E / sum |terms|"""
    exp, log, sqrt, where = lib.exp, lib.log, lib.sqrt, (np.where if lib is np else lambda c, a, b: a if c else b)
    g, d, nu, mS, mI, mR = [exp(q) for q in v[:6]]
    if closed:
        mS = mI = mR = 0 * g
    r, e, a = g + mI, d + mR, mS + nu
    X = 1 / (1 + exp(-v[6])) * (d / (d + nu) if closed else mS * e / (a * e - d * nu))
    Y = (1 - X * (1 + nu / d)) / (1 + g / d) if closed else (mS * e - (a * e - d * nu) * X) / (e * r - d * g)
    Z = (g * Y + nu * X) / e
    x, y, z = X * exp(v[7]), Y * exp(v[8]), Z * exp(v[9])
    if closed:
        s = x + y + z
        x, y, z = x / s, y / s, z / s
    D, tau = d * Z, ((r - e) + sqrt((r - e) ** 2 + 4 * g * d)) / (2 * g)
    P1 = lambda t: X + Y + t * Z
    I = nu >= g
    if closed:
        t, w, k = 1 + 0 * g, 0 * g, where(I, d / (d + g), D / (g * P1(1)))
        ok = True
    else:
        ok = (g - nu) * tau <= g - nu + mI - mS
        diff = where(I, -1 + 0 * g, g - nu)
        c = (r - a) / diff
        rc = r - c * g
        fc = c * e - d - c * rc
        q = 1 - nu / g
        # H(t) = 0, solved without cancellation
        A2, B2, C2 = g * Z, (e - r) * Z + q * g * X, -d * Z - q * r * X
        S2 = sqrt(B2 * B2 - 4 * A2 * C2)
        tH = where(B2 > 0, -2 * C2 / (B2 + S2), (S2 - B2) / (2 * A2))
        IIa = fc * Z >= q * rc * X
        t = where(I, tau, where(IIa, tH, c))
        w0 = d * g / (e * r - d * g)
        # IIb; fc = 0 (IIc) is tested exactly in vdot_exact.py
        wb = q * X * d / (P1(c) * where(fc > 0, fc, 1 + 0 * g))
        w = where(I, w0, where(IIa, w0, wb))
        k = where(I, d / (e + t * g), D / (g * P1(t)))
        ok = ok & (I | IIa | (fc > 0)) if lib is np else ok and (I or IIa or fc > 0)
        if mode == 'beyond':
            ok = (g - nu) * tau > g - nu + mI - mS
            t, w, k = tau, w0, d / (e + tau * g)
    if mode == 'half':
        w = w / 2
    if mode == 'kappa':
        k = k * 1.5
    p, u = x / X, z / Z
    base = mS + d * z - a * x
    dz = g * y + nu * x - e * z
    dP = base - r * y + t * dz
    if closed:
        dP = 0 * g
    P, Ps = x + y + t * z, P1(t)
    T = [r * Y * log(p), -(1 - 1 / p) * base, -w * (1 - Ps / P) * dP, -k * (1 - 1 / u) * dz]
    return sum(T) / (sum(abs(s) for s in T) + 1e-300), ok


tot, neg, worst = 0, 0, {}
for closed in ([False] if mode == 'beyond' else [False, True]):
    cand = []
    for rep in range(12):
        N = 400000
        v = rng.normal(size=(10, N)) * np.array([1, 1.5, 1.5, 2, 2, 2, 2.5, 1, 1, 1])[:, None]
        m = rep % 4
        if m == 1:                                             # near nu = gamma and equal death rates
            v[2] = v[0] + rng.normal(size=N) * .05
            v[4:6] = v[3] + rng.normal(size=(2, N)) * .05
        if m == 2:
            v[7:] *= 4                                         # far states, also y close to 0
        if m == 3:
            v[7:] *= .03                                       # near the equilibrium
            v[3] -= 5                                          # almost no births: ell close to 1 - s
        with np.errstate(all='ignore'):
            q, ok = rel(v, closed)
        ok = ok & np.isfinite(q)
        tot += int(np.sum(ok))
        q = np.where(ok, q, 9.)
        for i in np.argsort(q)[:5]:
            cand.append((q[i], v[:, i]))
        neg += int(np.sum(q < -1e-9))
    cand.sort(key=lambda s: s[0])

    def f(s):
        with np.errstate(all='ignore'):
            q, ok = rel(s, closed)
        return float(q) if ok and np.isfinite(q) and max(abs(s)) < 14 else 9.

    low = []
    for q, v0 in cand[:60]:
        o = minimize(f, v0, method='Nelder-Mead', options=dict(maxiter=2500, maxfev=2500, xatol=1e-9, fatol=1e-14))
        low.append((o.fun, o.x))
    low.sort(key=lambda s: s[0])
    exact = [(rel([mp.mpf(float(s)) for s in v], closed, mp)) for _, v in low[:10]]
    worst['closed' if closed else 'open'] = float(min((q for q, ok in exact if ok), default=9))
print(f'{mode}: {tot} states, E < 0 in {neg}; lowest E/sum|terms| after descent, 60 digits: ' + ', '.join(f'{k} {v:.2e}' for k, v in worst.items()))

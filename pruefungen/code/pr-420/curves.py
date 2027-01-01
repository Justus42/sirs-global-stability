"""Reviewer check of pull request 420, section 4 (floating point, 50 digits at the end): inequality (U) on single curves.
On each curve the best lower and upper bounds for kappa are refined by local maximisation, not only read off a grid."""
import mpmath as mp
import numpy as np
from scipy.optimize import brentq

mp.mp.dps = 50


def eq(s, c, rho, m=mp):                                   # d = 1
    def S(F): p = 1 / (1 + s * F); x = p / F; return (x + s * p) / (x + p + 1 / c)
    F = mp.mpf(brentq(lambda t: float(S(np.exp(t)) - rho), -40, 60, xtol=1e-15))
    F = mp.findroot(lambda t: S(mp.exp(t)) - rho, F); F = mp.exp(F)
    p = 1 / (1 + s * F); x = p / F; n = x + p + 1 / c; x /= n; p /= n; z = 1 - x - p
    Lx, Lp = -c + rho * p / x**2, -c - rho / x
    Mx, Mp = -p / x**2 + c / (s * p), 1 / x + c / (s * p) + c * z / (s * p * p)
    # L_ + k M_ = C (1, s)/rho
    det = -Mx * s / rho + Mp / rho
    k = (Lx * s / rho - Lp / rho) / det; C = (-Mx * Lp + Mp * Lx) / det
    return x, p, k, C


def bounds(s, c, rho, q, C):
    def f(lp):
        x, p = mp.exp(q + lp / s), mp.exp(lp); z = 1 - x - p
        M = p / x + 1 / s - c * z / (s * p); R = C * mp.log((x + s * p) / rho) - (c * z - rho * p / x)
        return M, R, z
    sf, cf, rf, qf, Cf = map(float, (s, c, rho, q, C))
    top = brentq(lambda t: np.exp(min(qf + t / sf, 50)) + np.exp(t) - 1, -700 * sf - abs(qf) * sf - 50, 0)
    t = np.sort(np.concatenate([top - np.logspace(-12, 2.5, 30000), [top]]))
    with np.errstate(all='ignore'):
        x, p = np.exp(qf + t / sf), np.exp(t); z = np.maximum(1 - x - p, 0); r = np.exp(t - qf - t / sf)
        M = r + 1 / sf - cf * z / (sf * p); R = Cf * np.log((x + sf * p) / rf) - (cf * z - rf * r); v = R / M
    ok = np.isfinite(v); res = []
    for sign in (1, -1):                                  # upper bound: min over M>0; lower: max over M<0
        sel = ok & (sign * M > 0)
        if not sel.any(): res.append(mp.inf * sign); continue
        i = np.where(sel, sign * v, np.inf).argmin(); lo, hi = t[max(i - 2, 0)], t[min(i + 2, len(t) - 1)]
        g = lambda y: (lambda a: sign * a[1] / a[0] if sign * a[0] > 0 else mp.inf)(f(y))
        a, b = mp.mpf(lo), mp.mpf(hi)
        for _ in range(120):
            u, w = a + (b - a) * mp.mpf('.382'), a + (b - a) * mp.mpf('.618')
            a, b = (a, w) if g(u) < g(w) else (u, b)
        res.append(sign * min(g((a + b) / 2), g(mp.mpf(t[i]))))
    return res[1], res[0]


def worst(s, c, rho, dqs):
    s, c, rho = map(mp.mpf, (s, c, rho)); x, p, k, C = eq(s, c, rho); qe = mp.log(x) - mp.log(p) / s; out = None
    for dq in dqs:
        lo, up = bounds(s, c, rho, qe + dq * max(1, .3 / float(s)), C)
        rel = float((up - lo) / max(abs(up), abs(lo))) if mp.isfinite(lo) and mp.isfinite(up) else np.inf
        if out is None or rel < out[0]: out = (rel, float(dq), float(lo), float(up))
    return out, float(C)


if __name__ == '__main__':
    print("the two tightest cases of certificate.txt at the reported curve: (up-lo)/max(|up|,|lo|), dq, lower, upper; C")
    print(" ", *worst(.05106787005411052, .0025731068043424368, .977617416906532, [-.7851212080198778]))
    print(" ", *worst(.6428386040080237, .0014260918290314433, .9762399277429369, [.36159952232750714]))
    rng = np.random.default_rng(420); w = []; Cs = []
    for _ in range(40):
        s, c, rho = rng.uniform(.01, .99), 10**rng.uniform(-3, 3), 1 / (1 + 10**rng.uniform(-2, 2.5))
        o, C = worst(s, c, rho, np.r_[-np.logspace(-.7, 1.5, 7), np.logspace(-.7, 1.5, 7)]); w.append((*o, s, c, rho)); Cs.append(C)
    print("40 own random cases, 14 curves each: smallest relative gap", *["%.4g" % v for v in min(w)], "| empty intervals:", sum(v[0] <= 0 for v in w), "| smallest C %.3g" % min(Cs))

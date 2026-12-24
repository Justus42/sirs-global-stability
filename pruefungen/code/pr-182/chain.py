"""PR 182, finding 4 corrected: chain of equal cities, first case in city 1, all others start at exactly ZERO infected.
The first day is the exact linear solution (matrix exponential of the full chain, entries >= 0), then log variables.  Compared with the
speed of a travelling front, min over s of growth(s)/s, and with artificial floors, which start epidemics of their own."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize_scalar
from mpmath import mp, matrix, mpf, taylor
Y, ga, R = 365.25, 1 / 7, 3.
mp.dps = 60


def first_day(M, y0):
    """exp(M) y0 by its series with 60 digits: M = nonnegative part - ga, no cancellation"""
    n = len(y0)
    B = M + ga * np.eye(n)
    t = [mpf(v) for v in y0]
    s = list(t)
    for k in range(1, 120):
        t = [sum(mpf(B[i, j]) * t[j] for j in range(max(0, i - 1), min(n, i + 2))) / k for i in range(n)]
        s = [a + b for a, b in zip(s, t)]
    return np.array([float(mp.log(v) - mpf(ga)) for v in s])


for eps in (.01, .1):
    n = 40
    A = np.eye(n, k=1) + np.eye(n, k=-1)
    W = (np.diag(1 - eps / 2 * A.sum(1)) + eps / 2 * A) * R * ga
    y0 = np.zeros(n); y0[0] = 1e-5
    c = minimize_scalar(lambda s: (R * ga * (1 - eps + eps * np.cosh(s)) - ga) / s, bounds=(.1, 12), method="bounded")
    print("eps=%.2f: front theory %.2f days per city, %.0f days for 39 cities" % (eps, 1 / c.fun, 39 / c.fun))
    for nm, l0 in (("zero start", first_day(W - ga * np.eye(n), y0)), ("floor 1e-30", np.log(np.maximum(y0, 1e-30))), ("floor 1e-14", np.log(np.maximum(y0, 1e-14)))):
        def f(t, u):
            l, z = u[:n], u[n:]
            y = np.exp(l)
            g = np.diag(W).copy()
            d = np.exp(np.clip(np.diff(l), -700, 700))
            g[:-1] += W[0, 1] * d; g[1:] += W[0, 1] / d
            return np.r_[(1 - y - z) * g - ga, ga * y - z / Y]
        for meth, tol in (("LSODA", 1e-9), ("Radau", 1e-7)):
            s = solve_ivp(f, (0, 700), np.r_[l0, np.zeros(n)], meth, rtol=tol, atol=1e-10, t_eval=np.arange(0, 700, .25))
            t = [s.t[np.argmax(q > np.log(.1))] for q in s.y[:n]]
            print("   %-12s %-6s first wave reaches 10 %% in city 1 on day %.0f, in the last one on day %.0f, difference %.0f" % (nm, meth, t[0], max(t), max(t) - t[0]))

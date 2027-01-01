"""Numerical check for SettlingAlways: R0 up to 60, rare types with very long protection. Floating point, hint only. Needs numpy, scipy."""
import numpy as np
from scipy.optimize import brentq

rs = np.random.default_rng(7)


def course(R, c, m, w, g, lo, width, pastrate, tmax, h):
    """Two equal descriptions are used: y, z i as ordinary equations (exact step for constant J), F by convolution with a pulse."""
    N = int(tmax / h); L = int((lo + width) / h) + 1; a = (np.arange(L) + .5) * h
    later = [c * (np.exp(-gi * a) - np.exp(-c * a)) / (c - gi) for gi in g]
    Q = np.exp(-m * a) * (np.exp(-c * a) + sum(wi * x for wi, x in zip(w, later)))
    lam = ((a > lo) & (a < lo + width)) * Q; lam *= R / (lam.sum() * h)
    T = 1 / (c + m) + (c / (c + m) * w / (g + m)).sum()
    J = np.full(N + L + 1, 0.); J[:L] = pastrate                         # infections before time 0 on [-L h, 0]
    y = pastrate * (1 - np.exp(-(c + m) * L * h)) / (c + m); z = np.zeros(len(g)) + 0.
    S = np.zeros(N)
    for t in range(N):
        F = (lam * J[t:t + L][::-1]).sum() * h
        S[t] = 1 - y - z.sum(); j = S[t] * (1 - np.exp(-F * h)) / h; J[t + L] = j   # never more than are susceptible
        y2 = y + h * (j - (c + m) * y); z2 = z + h * (c * w * y - (g + m) * z)
        y, z = y + h / 2 * (j - (c + m) * y + j - (c + m) * y2), z + h / 2 * (c * w * y - (g + m) * z + c * w * y2 - (g + m) * z2)
    return S * R, T, ((1 / (c + m) + 1 / (g + m)) / T - 1).max() * (R - 1)


rows = []
while len(rows) < 24:
    R = 10 ** rs.uniform(.3, 1.78); c = 1.; m = rs.choice([0., 10 ** rs.uniform(-3, -1.5)])
    n = rs.integers(1, 4); w = 10 ** rs.uniform(-3, 0, n); w *= min(1, rs.uniform(.3, 1) / w.sum()); g = 10 ** rs.uniform(-2.5, .8, n)
    if m: g[0] = 0
    T = 1 / (c + m) + (c / (c + m) * w / (g + m)).sum(); h = min(.05, .1 * T / (R - 1))
    lo = rs.uniform(0, 2); x, T, cond = course(R, c, m, w, g, lo, .4, rs.uniform(.01, .3), 3000, h)
    k = len(x) // 10
    f = brentq(lambda f: f * T / R + f * h / (R * (1 - np.exp(-f * h))) - 1, 1e-9, 2 * R)   # equilibrium of the scheme itself
    rows.append((np.ptp(x[9 * k:]), np.ptp(x[k:2 * k]), x[9 * k:].mean(), R, cond, w.min(), x.min(), x[9 * k:].mean() - f * h / (1 - np.exp(-f * h)), h, T))
rows.sort(reverse=True); r = np.array(rows)
print("24 random cases, R0 from %.1f to %.1f, condition (tau/T-1)(R0-1) from %.1f to %.0f, %d of them above 9 or with R0 > 10" %
      (r[:, 3].min(), r[:, 3].max(), r[:, 4].min(), r[:, 4].max(), ((r[:, 4] > 9) | (r[:, 3] > 10)).sum()))
print("swing of R0*S: t in 10-20 %% of 3000 up to %.3g, last tenth up to %.3g; mean of R0*S at the end %.5f to %.5f; smallest R0*S %.2g" %
      (r[:, 1].max(), r[:, 0].max(), r[:, 2].min(), r[:, 2].max(), r[:, 6].min()))
print("worst (late swing, early swing, mean, R0, condition):", r[:3, :5].round(4).tolist())
print("distance of the end value from the equilibrium of the scheme with its step h: at most %.2g; h from %.4f to %.3f; largest (R0*S - 1) / h: %.2f" %
      (abs(r[:, 7]).max(), r[:, 8].min(), r[:, 8].max(), ((r[:, 2] - 1) / r[:, 8]).max()))

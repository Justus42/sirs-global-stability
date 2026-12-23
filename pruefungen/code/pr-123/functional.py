"""Attack on (Z) that uses no certificate.  If a function U as in section 7 exists, then for EVERY periodic course s(t) in (0, 1+P]
   mean over one period of  h(1/s) + (1 - 1/s)(nu x^ - de z^)/J*   >= 0 .
We minimise that mean over s, the period and P, with rates in rows (a), (b).  Control: rates outside all rows."""
import sys
import time
import numpy as np
from scipy.optimize import minimize
from certificate_rows import row

rng = np.random.default_rng(int(sys.argv[1]))
sec, control = float(sys.argv[2]), len(sys.argv) > 3
n = 96


def draw():
    while True:
        r = np.exp(rng.uniform(-2.5, 2.5, 6))
        r[1] *= rng.random() > 0.4
        r[5] *= rng.random() > 0.6
        if rng.random() < 0.6:                         # edges of (b) and (a)
            al, ka, ga, nu, de, mu = r
            if ka < ga:
                r[3] = max(rng.choice([5 / 6, 0.5]) * de * (1 + 1e-9) - mu, ka)
            else:
                lo, hi = 0.0, ka                       # smallest nu allowed in (a)
                for _ in range(60):
                    mid = (lo + hi) / 2
                    lo, hi = (lo, mid) if row(al, ka, ga, mid, de, mu)[0] else (mid, hi)
                r[3] = hi
        if control:
            r[3] *= rng.uniform(0, 0.3)
        a, b = row(*r)
        if control != bool(a or b):
            return r


def value(w, lT, lP, r):
    """s piecewise constant on n equal cells: such a course is admissible, and z^ is integrated exactly over every cell.
    (A first version used the trigonometric interpolant.  It leaves (0, 1+P] between the nodes and gave false alarms at P = 1e-4.)"""
    al, ka, ga, nu, de, mu = r
    k_, g, nn = ka + mu, ga + mu, nu + mu
    m, Gam = al + g, g * (al + k_) / (al + g)
    H = Gam * (nn + de) / (Gam + de)
    lT, P = np.clip(lT, -30, 30), np.exp(np.clip(lP, -9, 9))
    dt = np.exp(lT) / n
    D1, D0 = m + k_ + de, m * (Gam + de)
    rt = np.sqrt(complex(D1**2 / 4 - D0))
    rt = rt if abs(rt) > 1e-6 * D1 else 1e-6 * D1
    p = np.array([D1 / 2 - rt, D1 / 2 + rt])
    c = np.array([((nn - k_) * (m - p[0]) - al * (g - k_)) / (p[1] - p[0]), ((nn - k_) * (m - p[1]) - al * (g - k_)) / (p[0] - p[1])])
    full = 2j * np.pi * np.arange(n) / n                   # full spectrum: complex poles come in conjugate pairs
    E = np.exp(full)
    Kf = sum(ci * (((-np.expm1(-pi * dt) / (pi * dt)) ** 2 * dt) / (E - np.exp(-pi * dt)) + (1 + np.expm1(-pi * dt) / (pi * dt)) / pi) for pi, ci in zip(p, c))
    mult = (nn - de * Kf) / (H * P)
    sm = 1 / (1 + np.exp(w))                               # 1 - logistic(w)
    u = P - (1 + P) * sm
    s = np.maximum((1 + P) / (1 + np.exp(-w)), 1e-280)
    q = np.fft.ifft(mult * np.fft.fft(u)).real
    qT = lambda v: np.fft.ifft(np.conj(mult) * np.fft.fft(v)).real
    v = np.where(abs(u) < 1e-3, u, 0)
    h = np.where(abs(u) < 1e-3, v**2 / 2 - 2 * v**3 / 3 + 3 * v**4 / 4 - 4 * v**5 / 5, np.log(s) - u / s)
    f, N = np.mean(h + u / s * q), np.mean(h) + 1e-22      # tiny floor: otherwise the search collapses to s = 1
    df = (u / s**2 + q / s**2 + qT(u / s)) / n
    dN = u / s**2 / n
    grad = (df / N - f / N**2 * dN) * s * sm
    return f / N, grad


end, runs, neg, low, where, flat = time.time() + sec, 0, 0, 9.0, None, 0
while time.time() < end:
    r = draw()
    slow = np.sqrt((r[2] + r[5]) * r[4])
    lT, lP = np.log(rng.uniform(0.5, 20) / slow), rng.uniform(-7, 5)
    t = np.arange(n) / n * 2 * np.pi
    w = sum(rng.normal() * 3 / k * np.sin(k * t + rng.uniform(0, 6.3)) for k in range(1, 5)) * rng.choice([0.1, 1, 1]) - lP
    for _ in range(3):                                 # alternate: course, then period and P
        w = np.clip(minimize(value, w, args=(lT, lP, r), jac=True, method="L-BFGS-B", bounds=[(-40, 25)] * n, options=dict(maxiter=120)).x, -40, 25)
        z = minimize(lambda z: value(w, z[0], np.clip(z[1], -9, 9), r)[0], [lT, lP], method="Nelder-Mead", options=dict(maxfev=50))
        lT, lP = z.x[0], np.clip(z.x[1], -9, 9)
    v = value(w, lT, lP, r)[0]
    runs += 1
    if abs((1 + np.exp(z.x[1])) / (1 + np.exp(-w)) - 1).max() < 1e-9:
        flat += 1
        continue
    neg += v < -1e-6
    if v < low:
        low, where = v, (r, lP)
print("%s: %d minimisations (%d collapsed to s = 1), %d negative, smallest value / mean h(1/s) = %.5f" % ("control" if control else "rows (a), (b)", runs, flat, neg, low))
print("   there al, ka, ga, nu, de, mu = %s, P = %.3g" % (np.array2string(where[0], precision=3), np.exp(where[1])))

"""One city, contact rate R0 g (1 + eps cos(2 pi t / T)), w = 1, g = c.
For each strength eps: the smallest c = g/w for which the T-periodic wave is unstable for
some R0 and some T (local test: Newton + multipliers).  Follows ONE wave from eps = 0: a second
annual wave is invisible here, see second.py."""
import sys
from multiprocessing import Pool
import numpy as np
from numba import njit
from scipy.optimize import minimize


@njit(cache=True)
def period_map(u, r, R, c, eps, T, res):
    q = np.array([u, r, 1.0, 0.0, 0.0, 1.0])
    om = 2 * np.pi / T

    def f(q, t):
        b = R * c * (1 + eps * np.cos(om * t))
        i, r = np.exp(q[0]), q[1]
        s = 1 - i - r
        B, D = i * (b * s + 1), -(b * i + 1)
        return np.array([b * s - c, c * i - r, -b * q[4], -b * q[5],
                         D * q[4] + B * q[2], D * q[5] + B * q[3]])
    t = 0.0
    hmax = T / (16 * res)
    while t < T:
        i = np.exp(q[0]); b = R * c * (1 + eps)
        h = min(hmax, 1 / (res * (b * max(i, 0.0) + c * abs(R * (1 - i - q[1]) - 1) + 1
                                  + np.sqrt(b * i * (b + 1)))), T - t)
        a1 = f(q, t); a2 = f(q + h / 2 * a1, t + h / 2)
        a3 = f(q + h / 2 * a2, t + h / 2); a4 = f(q + h * a3, t + h)
        q = q + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
        t += h
        if T - t < 1e-12 * T:
            break
    return q


@njit(cache=True)
def annual(R, c, eps, T, res):
    """T-periodic wave by continuation in eps; returns ok, u, r, tr, det."""
    i = (1 - 1 / R) / (1 + c)
    u, r = np.log(i), c * i
    e, de = 0.0, min(0.1, eps)
    tr = det = 0.0
    while e < eps - 1e-12:
        en = min(e + de, eps)
        x, y, ok = u, r, False
        for _ in range(12):
            q = period_map(x, y, R, c, en, T, res)
            a, b, d, g = q[2] - 1, q[3], q[4], q[5] - 1
            D = a * g - b * d
            dx = -(g * (q[0] - x) - b * (q[1] - y)) / D
            dy = -(a * (q[1] - y) - d * (q[0] - x)) / D
            if not (abs(dx) < 3 and abs(dy) < 0.6):
                break
            x += dx; y += dy
            if not (0 <= y < 1 and x < 0):
                break
            if abs(dx) + abs(dy) < 1e-9:
                ok = True
                break
        if ok:
            u, r, e = x, y, en
            tr, det = q[2] + q[5], q[2] * q[5] - q[3] * q[4]
            de = min(de * 1.5, 0.2)
        else:
            de /= 2
            if de < 1e-3:
                return False, u, r, 0.0, 0.0
    return True, u, r, tr, det


def F(y, c, eps, res=3.0):
    R, T = 1 + np.exp(np.clip(y[0], -5, 4)), np.exp(np.clip(y[1], -4, 3))
    ok, u, r, tr, det = annual(R, c, eps, T, res)
    if not ok:
        return 5.0
    return min(1 + tr + det, 1 - tr + det if 1 - tr + det < -1e-3 else 9)


def lowest(c, eps, starts):
    best = (9, None)
    G = [(F((a, b), c, eps), a, b) for a in np.linspace(-3, 3, 9)
         for b in np.linspace(-3, 2.5, 16)] if starts is None else [(0, *starts)]
    for _, a, b in sorted(G)[:3]:
        m = minimize(F, (a, b), args=(c, eps), method="Nelder-Mead",
                     options=dict(maxiter=120, xatol=1e-4, fatol=1e-7))
        if m.fun < best[0]:
            best = (m.fun, m.x)
    return best


def job(eps):
    lo, hi = 0.0, np.log(3000)
    x = None
    for _ in range(9):
        mid = (lo + hi) / 2
        f, z = lowest(np.exp(mid), eps, None)
        if f < 0:
            hi, x = mid, z
        else:
            lo = mid
    return eps, np.exp(lo), np.exp(hi), x


if __name__ == "__main__":
    E = [float(a) for a in sys.argv[1].split(",")]
    with Pool(4) as p:
        for eps, lo, hi, x in p.imap(job, E, chunksize=1):
            if x is None:
                print(f"eps={eps}: none up to g/w=3000"); continue
            R, T = 1 + np.exp(x[0]), np.exp(x[1])
            i = (1 - 1 / R) / (1 + hi)
            T0 = 2 * np.pi / np.sqrt(hi * (R - 1))
            print(f"eps={eps}: stable up to g/w={lo:.2f}, unstable at {hi:.2f} with R0={R:.3f} "
                  f"T*w={T:.3f} T0/T={T0/T:.2f} fine check F={F(x, hi, eps, 12.0):.4f}", flush=True)

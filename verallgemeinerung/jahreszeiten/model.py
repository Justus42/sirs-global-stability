"""SIRS / SAIRS models with a seasonal contact rate.  Time unit: one year.

One city (fast kernel, state y, z; x = 1 - y - z):
    y' = b(t) x y - (g + mu) y,   z' = g y + nu x - (d + mu) z,
    b(t) = R (g + mu) (1 + eps cos(2 pi t)).
g recovery, d loss of immunity, nu vaccination of susceptibles, mu births/deaths.
The year map is P: state at t = 0 -> state at t = 1.  A k-year rhythm is a
k-cycle of P.  RK4 with a fixed number of steps per year.
"""
import numpy as np
from numba import njit, prange

TP = 2 * np.pi


def steps(R, g, eps):
    return int(max(1000, 10 * R * g * (1 + eps)))


@njit(cache=True)
def rhs(y, z, b, g, d, nu, mu):
    x = 1 - y - z
    return (b * x - g - mu) * y, g * y + nu * x - (d + mu) * z


@njit(cache=True)
def year(y, z, R, g, d, eps, nu, mu, n):
    """One year; returns state, maximum, minimum and yearly mean of y."""
    h = 1.0 / n
    b0 = R * (g + mu)
    top, low, s = y, y, 0.0
    b1 = b0 * (1 + eps)
    for i in range(n):
        bm = b0 * (1 + eps * np.cos(TP * (i + 0.5) * h))
        b2 = b0 * (1 + eps * np.cos(TP * (i + 1) * h))
        k1, l1 = rhs(y, z, b1, g, d, nu, mu)
        k2, l2 = rhs(y + h / 2 * k1, z + h / 2 * l1, bm, g, d, nu, mu)
        k3, l3 = rhs(y + h / 2 * k2, z + h / 2 * l2, bm, g, d, nu, mu)
        k4, l4 = rhs(y + h * k3, z + h * l3, b2, g, d, nu, mu)
        y += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        z += h / 6 * (l1 + 2 * l2 + 2 * l3 + l4)
        b1 = b2
        top = max(top, y)
        low = min(low, y)
        s += y
    return y, z, top, low, s * h


KMAX = 24
SPLIT = 1e-3


@njit(cache=True)
def period(S, tol):
    """Smallest k with S[i] = S[i-k] (up to tol) over the last 3k rows, 0 if none.
    A slowly fading oscillation around a shorter rhythm looks like a k-cycle long before
    it has settled.  So k > 1 counts only if the k-cycle differs by more than SPLIT from
    every j-cycle, j a divisor of k; otherwise -1 (keep running)."""
    n, m = S.shape
    for k in range(1, KMAX + 1):
        w = 0.0
        for i in range(n - 3 * k, n):
            for l in range(m):
                w = max(w, abs(S[i, l] - S[i - k, l]))
            if w > tol:
                break
        if w <= tol:
            for j in range(1, k):
                if k % j == 0:
                    w = 0.0
                    for i in range(n - k, n):
                        for l in range(m):
                            w = max(w, abs(S[i, l] - S[i - j, l]))
                    if w < SPLIT:
                        return -1
            return k
    return 0


@njit(cache=True)
def settle(y, z, R, g, d, eps, nu, mu, n, trans, tol):
    """Run until the year map repeats with some period k <= KMAX (three times),
    at most `trans` years.  Returns k (0: no period found), peak, trough and
    mean of y over the last k (or 200) years, final state, years used."""
    done = 0
    block = 4 * KMAX
    S = np.empty((block, 2))
    while True:
        for i in range(block):
            y, z, a, b, c = year(y, z, R, g, d, eps, nu, mu, n)
            S[i, 0] = np.log(y) if y > 0 else -1e9
            S[i, 1] = z
        done += block
        if not (S[-1, 0] > -1e8):
            return -1, 0.0, 0.0, 0.0, y, z, done
        last = done >= trans
        k = period(S, SPLIT if last else tol)
        if last and k < 0:
            k = 1
        if k > 0 or last:
            m = k if k > 0 else 200
            top, low, s = 0.0, 1.0, 0.0
            for i in range(m):
                y, z, a, b, c = year(y, z, R, g, d, eps, nu, mu, n)
                top = max(top, a)
                low = min(low, b)
                s += c
            return k, top, low, s / m, y, z, done


@njit(parallel=True, cache=True)
def many(S, P, N, trans, tol):
    """S[i] = (y, z) start, P[i] = (R, g, d, eps, nu, mu)."""
    m = len(S)
    out = np.empty((m, 6))
    for i in prange(m):
        R, g, d, eps, nu, mu = P[i]
        k, a, b, c, y, z, t = settle(S[i, 0], S[i, 1], R, g, d, eps, nu, mu, N[i], trans, tol)
        out[i, 0], out[i, 1], out[i, 2], out[i, 3], out[i, 4], out[i, 5] = k, a, b, c, y, z
    return out


def starts(m, seed=0):
    """Mixed starts: y from 1e-12 to 0.5 (log-uniform), immune share uniform."""
    r = np.random.default_rng(seed)
    y = 10 ** r.uniform(-12, np.log10(0.5), m)
    z = r.uniform(0, 1, m) * (1 - y) * 0.999
    return np.column_stack([y, z])


def equilibrium(R, g, d, nu=0.0, mu=0.0):
    """Endemic equilibrium for eps = 0 (needs R X > 1)."""
    x = 1 / R
    y = ((d + mu) * (1 - x) - nu * x) / (g + d + mu)
    return y, 1 - x - y


@njit(cache=True)
def year_var(y, z, R, g, d, eps, nu, mu, n):
    """One year in (log y, z) with the derivative of the year map."""
    h = 1.0 / n
    b0 = R * (g + mu)
    s = np.array([np.log(y), z, 1.0, 0.0, 0.0, 1.0])

    def f(s, b):
        y = np.exp(s[0])
        x = 1 - y - s[1]
        A, B = -b * y, -b
        C, D = g * y - nu * y, -nu - d - mu
        return np.array([b * x - g - mu, g * y + nu * x - (d + mu) * s[1],
                         A * s[2] + B * s[4], A * s[3] + B * s[5],
                         C * s[2] + D * s[4], C * s[3] + D * s[5]])
    for i in range(n):
        b1 = b0 * (1 + eps * np.cos(TP * i * h))
        bm = b0 * (1 + eps * np.cos(TP * (i + 0.5) * h))
        b2 = b0 * (1 + eps * np.cos(TP * (i + 1) * h))
        k1 = f(s, b1)
        k2 = f(s + h / 2 * k1, bm)
        k3 = f(s + h / 2 * k2, bm)
        k4 = f(s + h * k3, b2)
        s = s + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    return s


@njit(cache=True)
def newton(u, z, R, g, d, eps, nu, mu, n):
    """Fixed point of the year map in (log y, z).  Returns ok, u, z, |multiplier|, trace, det."""
    for it in range(40):
        s = year_var(np.exp(u), z, R, g, d, eps, nu, mu, n)
        a, b, c, e = s[2] - 1, s[3], s[4], s[5] - 1
        det = a * e - b * c
        r1, r2 = s[0] - u, s[1] - z
        du = -(e * r1 - b * r2) / det
        dz = -(-c * r1 + a * r2) / det
        q = max(abs(du) / 1.0, abs(dz) / 0.2)
        if not (q < 1e6):
            return False, u, z, 0.0, 0.0, 0.0
        if q > 1:
            du, dz = du / q, dz / q
        u, z = u + du, z + dz
        if q < 1e-10:
            tr, de = s[2] + s[5], s[2] * s[5] - s[3] * s[4]
            q2 = tr * tr / 4 - de
            m = np.sqrt(de) if q2 < 0 else abs(tr) / 2 + np.sqrt(q2)
            return True, u, z, m, tr, de
    return False, u, z, 0.0, 0.0, 0.0


@njit(cache=True)
def lyapunov(y, z, R, g, d, eps, nu, mu, n, years):
    """Largest Lyapunov exponent per year of the year map."""
    v0, v1, s = 1.0, 0.3, 0.0
    for i in range(years):
        q = year_var(y, z, R, g, d, eps, nu, mu, n)
        a = q[2] * v0 + q[3] * v1
        b = q[4] * v0 + q[5] * v1
        r = np.sqrt(a * a + b * b)
        s += np.log(r)
        v0, v1 = a / r, b / r
        y, z = np.exp(q[0]), q[1]
    return s / years


# ---------------------------------------------------------------- networks
@njit(cache=True)
def net_rhs(s, c, WA, WI, al, ka, ga, de, nu, mu, out):
    n = len(al)
    for i in range(n):
        a, y, z = s[3 * i], s[3 * i + 1], s[3 * i + 2]
        x = 1 - a - y - z
        f = 0.0
        for j in range(n):
            f += WA[i, j] * s[3 * j] + WI[i, j] * s[3 * j + 1]
        f *= c[i]
        out[3 * i] = x * f - (al[i] + ka[i] + mu[i]) * a
        out[3 * i + 1] = al[i] * a - (ga[i] + mu[i]) * y
        out[3 * i + 2] = ka[i] * a + ga[i] * y + nu[i] * x - (de[i] + mu[i]) * z


@njit(cache=True)
def net_settle(s, eps, ph, WA, WI, al, ka, ga, de, nu, mu, n, trans, tol):
    """SAIRS network, season factor 1 + eps_i cos(2 pi (t - ph_i)) in city i.
    al = 0 and WI = 0 give the SIRS network with recovery rate ka.
    Returns period (0: none found, -1: the integration broke down), state, years used."""
    m = len(al)
    N = 3 * m
    h = 1.0 / n
    C = np.empty((2 * n + 1, m))
    for i in range(2 * n + 1):
        for j in range(m):
            C[i, j] = 1 + eps[j] * np.cos(TP * (i * h / 2 - ph[j]))
    k1, k2, k3, k4 = np.empty(N), np.empty(N), np.empty(N), np.empty(N)
    s = s.copy()
    block = 4 * KMAX
    S = np.empty((block, 2 * m))
    done = 0
    args = (WA, WI, al, ka, ga, de, nu, mu)
    while True:
        for q in range(block):
            for i in range(n):
                net_rhs(s, C[2 * i], *args, k1)
                net_rhs(s + h / 2 * k1, C[2 * i + 1], *args, k2)
                net_rhs(s + h / 2 * k2, C[2 * i + 1], *args, k3)
                net_rhs(s + h * k3, C[2 * i + 2], *args, k4)
                for l in range(N):
                    s[l] += h / 6 * (k1[l] + 2 * k2[l] + 2 * k3[l] + k4[l])
            for j in range(m):
                S[q, 2 * j] = np.log(max(s[3 * j] + s[3 * j + 1], 1e-300))
                S[q, 2 * j + 1] = s[3 * j + 2]
        done += block
        if not np.all(np.isfinite(s)):
            return -1, s, done
        last = done >= trans
        k = period(S, SPLIT if last else tol)
        if last and k < 0:
            k = 1
        if k > 0 or last:
            return k, s, done

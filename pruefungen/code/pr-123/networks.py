"""V' on networks that MIX the rows of the table, from the raw model with births: S, A, I with R = 1 - S - A - I.
Past: equilibrium for t < 0, then an arbitrary forced contact rate until T1 (any past is allowed), then the model itself.
V' is evaluated term by term, not by differences.  Rows: equal/a, I, II (older functions), a, b, M (certificate from a linear program)."""
import sys
import time
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import linprog
from scipy.signal import fftconvolve
from certificate_rows import row, old

rng = np.random.default_rng(int(sys.argv[1]))
sec = float(sys.argv[2])
h = lambda q: q - 1 - np.log(q)


class City:
    def __init__(self, r, kind):
        self.raw, self.kind = r, kind
        al, ka, ga, nu, de, mu = r
        self.al, self.k, self.g, self.n, self.de = al, ka + mu, ga + mu, nu + mu, de
        self.r, self.m, self.A = al + self.k, al + self.g, self.n + de
        self.Gam = self.r * self.g / self.m
        self.H = self.Gam * self.A / (self.Gam + de)
        self.D1, self.D0 = self.m + self.k + de, self.m * (self.Gam + de)
        rt = np.sqrt(complex(self.D1**2 / 4 - self.D0))
        rt = rt if abs(rt) > 1e-6 * self.D1 else 1e-6 * self.D1
        self.p = np.array([self.D1 / 2 - rt, self.D1 / 2 + rt])
        q, co = self.p, self.al * (self.g - self.k)
        self.num = lambda x, y: ((x * (self.m - q[0]) + y) / (q[1] - q[0]), (x * (self.m - q[1]) + y) / (q[0] - q[1]))
        self.fun = lambda t, x, y: sum(c * np.exp(-pi * t) for c, pi in zip(self.num(x, y), q)).real
        self.K = lambda t: self.fun(t, self.n - self.k, -co)
        self.G = lambda t: self.fun(t, 0, 1)
        self.phi = lambda t: self.fun(t, 1, 0)
        self.C, self.Dfun = [], lambda t: 0 * t                       # list of (c, p)
        if kind in ("a", "equal"):
            if self.n < self.k:
                self.C = [((c / pi).real * de / self.H * (self.k - self.n), pi.real) for c, pi in zip(self.num(1, 0), q)]
        elif kind == "b":
            t = np.linspace(0, 12 / self.p[0].real, 40001)
            p1 = self.D0 / self.D1
            M = (np.exp(p1 * t) * self.G(t)).max()
            self.C = [(de / self.H * co * M / p1, p1)]
            self.Dfun = lambda t: de / self.H * (self.n - self.k) * np.maximum(-self.phi(t), 0)

    def lp(self):
        """best certificate for (M) on a grid of rates p_i; True if c + 2 d <= 1"""
        slow = self.p[0].real
        t = np.linspace(0, 1, 250) ** 2 * 25 / slow
        wt = np.gradient(t)
        ps = np.geomspace(0.15 * slow, 3 * abs(self.p[1]), 14)
        need = -self.de * self.K(t) / self.H
        A = -np.c_[ps * np.exp(-np.outer(t, ps)), np.eye(len(t))]
        s = linprog(np.r_[np.ones(14), 2 * wt], A_ub=A, b_ub=-need, method="highs")
        if s.status:
            return False
        self.C = [(c, p) for c, p in zip(s.x[:14], ps) if c > 1e-12]
        C = lambda t: sum((c * p * np.exp(-p * t) for c, p in self.C), 0 * t)
        self.Dfun = lambda t: np.maximum(-self.de * self.K(t) / self.H - C(t), 0)
        t = np.linspace(0, 1, 40001) ** 2 * 40 / slow
        self.cost = sum(c for c, p in self.C) + 2 * np.trapezoid(self.Dfun(t), t)
        return self.cost <= 0.9999


def draw(kind):
    while True:
        r = np.exp(rng.uniform(-1.3, 1.3, 6))
        r[1] *= rng.random() > 0.2
        r[5] *= rng.random() * (rng.random() > 0.4)
        if kind == "equal":
            r[2] = r[1] = max(r[1], 0.3)
        if kind == "I":
            r[3] = r[1] * rng.random()
        if kind == "b" and rng.random() < 0.5:
            r[3] = max(rng.choice([5 / 6, 0.5]) * r[4] * (1 + 1e-9) - r[5], r[1])
        a, b = row(*r)
        o = old(*r)
        if (kind in ("equal", "I", "II") and o == kind) or (kind == "a" and a and r[1] > r[2]) or (kind == "b" and b):
            return City(r, kind)
        if kind == "M" and not a and not b and o is None:
            c = City(r, kind)
            if c.lp():
                return c


def memory(ct, P, s, t, theta=1.0, qmem=1.0):
    """U' of section 7; also z^/x* = K * u"""
    N, dt = len(t), t[1]
    wt = np.r_[0.5, np.ones(N - 1)] * dt
    conv = lambda k, q: fftconvolve(k * wt, q)[:N] - 0.5 * dt * k * q[0]          # trapezoid; q = 0 before t = 0
    R, D = 1 + P, ct.Dfun(t)
    C = sum((c * p * np.exp(-p * t) for c, p in ct.C), 0 * t)
    Q = ct.H * (C + D) + ct.de * ct.K(t)
    assert Q.min() > -1e-8 * ct.H * ct.D1, (ct.kind, Q.min())
    hs, E = h(s), (s - 1) ** 2 / (2 * s)
    out = qmem * (hs * (Q @ wt) - conv(Q, hs)) / (ct.H * P) + (E * (D @ wt) - conv(D, E)) / P
    for c, p in ct.C:
        ti = 1 + conv(p * np.exp(-p * t), s - 1)
        assert ti.max() < R
        out = out - theta * c / R * np.log((R - ti) / P) * (s - ti)
    return out, conv(ct.K(t), s - 1)


def state(ct, B, c, xs, as_, ys, x, a, y, dx, da, dy):
    """time derivative of the older functions (type I and II of infektionsverlauf/SATZ.md, after removing vaccination)"""
    kE, gE, d = ct.k - ct.n, ct.g - ct.n, ct.de + ct.n
    z, zs, dz = 1 - x - a - y, 1 - xs - as_ - ys, -(dx + da + dy)
    D, e, v, u = c * ct.de * zs, a / as_, y / ys, z / zs
    if ct.kind == "I":
        M = as_ + ys
        th = as_ / M - kE * as_ / (kE * as_ + gE * ys)
        k = th * M
        w = (1 - th) * v + th * e
        return (k * D / (ct.g * ys) * (1 - 1 / v) * dy + D * M / (d * zs) * (1 - 1 / u) * dz
                + B / ((1 - th) * ct.r) * (((1 - th) * dy / ys + th * da / as_) / w - (1 - th) * dy / y - th * da / a)), z
    q = ct.al + kE - gE
    m, rr = np.array([ct.al / q, (kE - gE) / q]), np.array([gE, ct.al + kE])
    f = np.polysub(np.poly(rr), ct.de * np.array([m.sum(), -(m[0] * rr[1] + m[1] * rr[0])]))
    out, low = 0, z
    for Pl in np.roots(f).real:
        co = 1 - ct.de / (Pl - rr)
        pre = Pl / (Pl - ct.de)
        el = pre * (co[0] * (m[0] * a + y) + co[1] * m[1] * a + z)
        de = pre * (co[0] * (m[0] * da + dy) + co[1] * m[1] * da + dz)
        els = Pl * (1 - xs) / (Pl + ct.n)
        cl = (Pl - ct.de) / (ct.de**2 * (m / (Pl - rr) ** 2).sum() * Pl)
        lam = cl * els / zs
        out = out + D * lam * (1 - xs) / (Pl + ct.n) * (1 - els / el) * de / els
        low = np.minimum(low, el)
    return out, low


def one(kinds):
    n = len(kinds)
    Ct = [draw(k) for k in kinds]
    xs = 1 / (1 + np.exp(rng.uniform(-4, 3.4, n)))                    # P from 0.02 to 30; larger P: functional.py
    P = 1 / xs - 1
    get = lambda k: np.array([getattr(c, k) for c in Ct])
    al, r, g, de, nn, H = (get(k) for k in ("al", "r", "g", "de", "n", "H"))
    raw = np.array([c.raw for c in Ct])
    X = (raw[:, 5] + de) / (nn + de)                                  # susceptible share without infection
    Js = H * P * xs
    as_, ys = Js / r, Js / r * al / g
    if rng.random() < 0.4:                                            # directed ring plus own city
        mask = np.eye(n) + np.roll(np.eye(n), 1, axis=1) > 0
    else:
        mask = np.ones((n, n)) > 0
    WA, WI = (rng.exponential(1, (n, n)) ** 2 * mask for _ in range(2))
    WA = WA * (rng.random(n) < 0.6)                                   # some first stages latent
    WI = WI + 1e-3 * mask
    sc = Js / (xs * (WA @ as_ + WI @ ys))
    WA, WI = WA * sc[:, None], WI * sc[:, None]
    fs = WA @ as_ + WI @ ys
    fast = max(r.max(), g.max(), (nn + de).max(), max(c.D1 for c in Ct), fs.max())
    slow = min(g.min(), min(c.p[0].real for c in Ct), (nn + de).min())
    T1 = rng.uniform(1, 8) / slow
    T = T1 + 6 / slow
    N = 1 << 15
    if T * fast / N > 0.03:
        T1, T = T1 * 0.03 * N / (T * fast), 0.03 * N / fast
    t = np.linspace(0, T, N)
    i1 = np.searchsorted(t, T1)
    T1 = t[i1]
    # raw model: S = X x, stages scaled by X, contact matrices divided accordingly
    mu, nu = raw[:, 5], raw[:, 3]
    BA, BI = WA / X, WI / X
    amp, om, ph = rng.uniform(0, 3, (2, n)), np.exp(rng.uniform(np.log(slow), np.log(fast), (2, n))), rng.uniform(0, 6.3, (2, n))
    shift = rng.choice([0, -4, 3], n, p=[0.6, 0.2, 0.2])

    def rhs(tt, z):
        S, A, I = z.reshape(3, n)
        f = fs * np.exp((amp * (np.sin(om * tt + ph) - np.sin(ph))).sum(0) + shift * min(1, tt * slow)) if tt < T1 else BA @ A + BI @ I
        J = S * f
        return np.r_[mu * (1 - S) - nu * S + de * (1 - S - A - I) - J, J - r * A, al * A - g * I]

    z0 = np.r_[X * xs, X * as_, X * ys]
    assert abs(rhs(T1 + 1, z0)).max() < 1e-11 * fast
    s1 = solve_ivp(rhs, (0, T1), z0, method="LSODA", t_eval=t[:i1 + 1], rtol=1e-9, atol=1e-13, max_step=1 / fast)
    s2 = solve_ivp(rhs, (T1, T + 1e-9), s1.y[:, -1], method="LSODA", t_eval=t[i1:], rtol=1e-9, atol=1e-13)
    x, a, y = np.c_[s1.y[:, :-1], s2.y].reshape(3, n, -1) / X[:, None]
    bA, bI = xs[:, None] * WA * as_, xs[:, None] * WI * ys
    Mx = (bA + bI) / Js[:, None]
    lhs = np.r_[Mx.T - np.eye(n), np.ones((1, n))]
    c = np.linalg.lstsq(lhs, np.r_[np.zeros(n), 1], rcond=None)[0] / Js
    assert c.min() > 0
    Vd, Npart, size = np.zeros((3, N - i1))
    err, gaps, weak, alone = 0, [], [], []
    lowest = np.inf
    f = WA @ a + WI @ y
    for i, ct in enumerate(Ct):
        s = x[i] / xs[i]
        xi, ai, yi, B = x[i, i1:], a[i, i1:], y[i, i1:], c[i] * Js[i]
        J = xi * f[i, i1:]
        dx, da, dy = ct.A * (1 - xi) - ct.de * (ai + yi) - J, J - ct.r * ai, ct.al * ai - ct.g * yi
        terms = [c[i] * (1 - xs[i] / xi) * dx, c[i] * (1 - as_[i] / ai) * da, c @ bI[:, i] / (Js @ np.eye(n)[i]) * Js[i] / (ct.g * ys[i]) * (1 - ys[i] / yi) * dy]
        base = sum(terms)
        e, v, sn = ai / as_[i], yi / ys[i], xi / xs[i]
        j_, qI = J / Js[i], c @ bI[:, i]
        phi = j_ / sn
        beta = c[i] * np.r_[bA[i], bI[i]]
        ev = np.r_[a[:, i1:] / as_[:, None], y[:, i1:] / ys[:, None]]
        first = B * h(j_ / e)                                          # part of N that type I may use
        other = qI * h(e / v) + B * np.log(phi) - beta @ np.log(ev)
        assert other.min() > -1e-9 * B
        own = c[i] * (1 - 1 / sn) * (dx + J) - B * np.log(sn)
        if ct.kind in ("I", "II"):
            U, low = state(ct, B, c[i], xs[i], as_[i], ys[i], xi, ai, yi, dx, da, dy)
            lowest = min(lowest, low.min())
            if ct.kind == "I":
                alone.append((own + U)[3:].max() > 1e-6 * B)
                own, first = own - first, 0 * first
            weak_U = [0.6 * U]
        else:
            U, Z = memory(ct, P[i], s, t)
            true = -(x[i] - xs[i] + a[i] - as_[i] + y[i] - ys[i]) / xs[i]
            err = max(err, abs(Z - true).max() / abs(true).max())
            weak_U = [B * memory(ct, P[i], s, t, theta=0.3)[0][i1:], B * memory(ct, P[i], s, t, qmem=0.5)[0][i1:], 0 * U[i1:]]
            U = B * U[i1:]
        big = (abs(own) + abs(U) + B * h(1 / sn))
        big = big + 1e-7 * big.max()
        gaps.append(((own + U) / big)[3:].max())                       # must be <= 0 city by city
        weak.append(max(((own + w) / big)[3:].max() for w in weak_U))
        Vd = Vd + base + U
        Npart = Npart - first - other + own + U
        size += sum(abs(q) for q in terms) + abs(U)
    size = size + 1e-9 * size.max()
    return (Vd / size)[3:].max(), max(gaps), sum(w > 1e-3 for w in weak), err, lowest, (abs(Vd - Npart) / size).max(), T * slow, sum(alone)


if __name__ == "__main__":
    end, res, seen = time.time() + sec, [], {}
    names = ["equal", "I", "II", "a", "b", "M"]
    while time.time() < end:
        n = rng.integers(2, 5)
        kinds = list(rng.choice(names, n, replace=False))
        if not set(kinds) & {"a", "b", "M"}:
            continue
        res.append(one(kinds))
        for k in kinds:
            seen[k] = seen.get(k, 0) + 1
    r = np.array(res)
    print("%d networks, 2 to 4 cities, all rows different within a network; cities per row: %s" % (len(r), {str(k): v for k, v in sorted(seen.items())}))
    print("  z^ = K * x^: largest relative error %.1e;  smallest z or l_l in older cities %.1e;  time span * slowest rate, median %.1f" % (r[:, 3].max(), r[:, 4].min(), np.median(r[:, 6])))
    print("  V' = -(N terms) + (city terms): largest relative error %.1e" % r[:, 5].max())
    print("  V'/size of its terms: largest %.1e  (above 1e-5: %d)" % (r[:, 0].max(), (r[:, 0] > 1e-5).sum()))
    print("  city by city, inequality (Z) or its older version: largest %.1e  (above 1e-5: %d)" % (r[:, 1].max(), (r[:, 1] > 1e-5).sum()))
    print("  type I cities without the term -B h(j/e) of the infection part: violated in %d of %d" % (r[:, 7].sum(), seen.get("I", 0)))
    print("  control, weakened U: violated in %d of %d cities" % (r[:, 2].sum(), sum(seen.values())))

"""Reviewer's check of SATZ.md section 2 (PR 237): Re P^(iw) >= (2 h0 - E h(D)) / (w^2 + h0^2) for non-decreasing risk h.

Step functions: P^ in closed form. Smooth curves and curves that reach 0 in finite time: mpmath quadrature.
"""
import sys
import numpy as np
import mpmath as mp


def step(h, t, w):
    """h: risks (k+1), t: jump times (k). Returns Re P^(iw) and E h(D)."""
    t0 = np.concatenate([[0], t])
    dt = np.diff(t0)
    P = np.exp(-np.concatenate([[0], np.cumsum(h[:-1] * dt)]))
    P1 = np.concatenate([P[1:], [0]])
    te = np.concatenate([t, [0]])
    z = h[:, None] + 1j * w[None, :]
    val = (P[:, None] * np.exp(-1j * t0[:, None] * w) - P1[:, None] * np.exp(-1j * te[:, None] * w)) / z
    return val.sum(axis=0).real, (h * (P - P1)).sum()


def scaled(rng, K):
    """random non-decreasing step function with h0 = 1 and E h(D) = K"""
    k = rng.integers(1, 9)
    inc = rng.exponential(size=k) * 10 ** rng.uniform(-2, 2, size=k)
    t = np.sort(rng.exponential(size=k) * 10 ** rng.uniform(-2, 0.5))
    lo, hi = -40.0, 40.0
    for _ in range(200):
        m = (lo + hi) / 2
        h = 1 + np.concatenate([[0], np.cumsum(inc)]) * np.exp(m)
        e = step(h, t, np.array([1.0]))[1]
        lo, hi = (m, hi) if e < K else (lo, m)
    return h, t, e


def random_steps(rng, K, n):
    neg = below = 0
    small = np.inf
    done = 0
    while done < n:
        h, t, e = scaled(rng, K)
        if abs(e - K) > 1e-6 or h[-1] > 1e8:
            continue
        done += 1
        w = np.concatenate([10 ** rng.uniform(-2, 4, size=3000), (2 * np.arange(200) + 1) * np.pi / t[rng.integers(len(t))]])
        r, _ = step(h, t, w)
        q = r * (w ** 2 + 1)
        tol = 1e-9 * (1 + w)
        neg += (q < -tol).any()
        below += (q < 2 - e - tol).any()
        small = min(small, q.min())
    print(f"steps, E h(D) = {K} h0: Re P^ < 0 for {neg} of {n}, below the bound for {below}, smallest (w^2+h0^2) Re P^/h0 = {small:.4f}")


def quad_curve(name, P, Eh, h0, end, ws):
    out = []
    for w in ws:
        if end is None:
            v = mp.quadosc(lambda t: P(t) * mp.cos(w * t), [0, mp.inf], omega=w)
        else:
            n = int(w * end / mp.pi) + 2
            v = mp.quad(lambda t: P(t) * mp.cos(w * t), mp.linspace(0, end, n))
        out.append((v, (2 * h0 - Eh) / (w ** 2 + h0 ** 2)))
    ok = all(a >= b - mp.mpf(10) ** -12 for a, b in out)
    print(f"{name}: E h(D)/h0 = {mp.nstr(Eh / h0, 6)}, min Re P^ on grid {mp.nstr(min(a for a, _ in out), 5)}, bound holds: {ok}")


def main():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    for K in (1.2, 1.9, 2.0, 2.05, 3.0):
        random_steps(rng, K, 1500)
    # single jump h0 = 1 -> h1 at time s: sharpness, exact formula with 60 digits
    mp.mp.dps = 60
    for K in ("2", "2.0001", "2.01"):
        neg = 0
        for _ in range(300):
            s = mp.mpf(10) ** mp.mpf(rng.uniform(-3, 1))
            h1 = 1 + (mp.mpf(K) - 1) * mp.exp(s)
            bad = False
            for k in list(range(40)) + [10 ** j for j in range(2, 12)]:
                w = (2 * k + 1) * mp.pi / s
                a = 1 / mp.mpc(1, w)
                v = a + mp.exp(-s) * mp.expj(-w * s) * (1 / mp.mpc(h1, w) - a)
                bad |= v.real < 0
            neg += bad
        print(f"single jump, E h(D) = {K} h0: Re P^ < 0 for {neg} of 300")
    mp.mp.dps = 20
    ws = [mp.mpf(10) ** (mp.mpf(j) / 4) for j in range(-4, 9)]
    for k in (2, 2.5, 3):  # protection ends at time 1 for everybody at the latest, h -> infinity
        k = mp.mpf(k)
        quad_curve(f"P = (1-t)^{mp.nstr(k, 3)} on [0,1]", lambda t: (1 - t) ** k, k * k / (k - 1), k, 1, ws)
    for a in (0.5, 1, 1.6):  # Gompertz: h = e^{a t}
        a = mp.mpf(a)
        P = lambda t: mp.exp(-(mp.exp(a * t) - 1) / a)
        Eh = mp.quad(lambda t: mp.exp(2 * a * t) * P(t), [0, 1, 3, 8 / a])
        quad_curve(f"Gompertz h = exp({mp.nstr(a, 3)} t)", P, Eh, mp.mpf(1), 6 / a, ws)
    for a in (0.5, 1, 2):  # h = 1 + a t
        a = mp.mpf(a)
        P = lambda t: mp.exp(-t - a * t * t / 2)
        Eh = mp.quad(lambda t: (1 + a * t) ** 2 * P(t), [0, 1, 4, 20])
        quad_curve(f"h = 1 + {mp.nstr(a, 3)} t", P, Eh, mp.mpf(1), 20, ws)
    # thresholds of section 6, own formulas
    w = np.linspace(1e-3, 400, 2_000_001)
    for k in (2, 2.5, 3, 4, 5, 10, 20):
        al = np.arctan(w / k)
        m = (np.cos(al) ** k * np.sin(k * al) / w).min()
        print(f"gamma shape {k}: threshold {'none' if m > -1e-9 else round(-1 / m, 1)}")
    for c in (0.1, 0.25, 0.5):
        r = 1 / (1 - c)
        z = 1j * w
        m = ((1 - np.exp(-z * c)) / z + np.exp(-z * c) / (r + z)).real.min()
        print(f"certain for {c} of the mean, then constant risk: threshold {round(-1 / m, 1)}")
    for j in (3, 5, 10):
        v, _ = step(np.array([1.0, j]), np.array([np.log(2)]), w)
        T = 0.5 + 0.5 / j
        m = v.min() / T
        print(f"risk jumps {j}-fold at half loss: threshold {'none' if m > -1e-9 else round(-1 / m, 1)}")


main()

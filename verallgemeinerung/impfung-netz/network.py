"""V along simulated networks.  History: equilibrium for t < 0, then a random contact pattern f(t) up to T1, then the model itself.
After T1 the function V of SATZ.md must never increase.  Control: V with all c_i equal.
First, city by city: under any forcing phi(t), V_i must not grow faster than J* c_i [h(phi) - (1-q) h(e) - q h(v)].
Control there: V_i without the history terms U_i."""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.signal import fftconvolve, lfilter
from model import City, draw

h = lambda q: q - 1 - np.log(q)


def history(ct, xs, P, x, t):
    """U(t) for one city; equilibrium for t < 0"""
    N, dt = len(t), t[1]
    s = x / xs
    K, D = ct.K(t), ct.D(t)
    p, m = ct.certificate()
    wt = np.r_[0.5, np.ones(N - 1)] * dt
    conv = lambda k, q: fftconvolve(k * wt, q)[:N]
    Q = ct.H * (np.exp(-np.multiply.outer(t, p)) @ (m * p) + D) + ct.de * K
    assert Q.min() > -1e-9 * ct.H * ct.D1
    prim = lambda q: np.r_[0, np.cumsum((q[1:] + q[:-1]) / 2)] * dt
    S, SA = prim(h(s)), prim((s - 1) ** 2 / (2 * s))
    u = ((Q @ wt) * S - conv(Q, S)) / (ct.H * P) + ((D @ wt) * SA - conv(D, SA)) / P
    R = 1 + P
    for pj, mj in zip(p, m):
        if mj > 0:
            q = np.exp(-pj * dt)                                    # mean over the past, exact for piecewise linear s
            w1 = 1 - (1 - q) / (pj * dt)
            rho = (R - 1 - lfilter([w1, 1 - q - w1], [1, -q], s - 1)) / P
            assert rho.min() > 0
            u += mj / pj * P / R * (rho * np.log(rho) - rho + 1)
    return u, conv(K, x - xs)


def free(rng, kind):
    """step 2 of the proof on its own: any course of x with 0 < x <= 1, no epidemic behind it"""
    ct = draw(rng, kind, 1.5)
    P = np.exp(rng.uniform(-3, 4))
    xs = 1 / (1 + P)
    N = 1 << 16
    fast = max(ct.D1, ct.A)
    t = np.linspace(0, N * 0.01 / fast, N)
    f = fast * np.exp(rng.uniform(-4, 0, 4))
    w = rng.exponential(2, 4) @ (np.sin(np.outer(f, t) + rng.uniform(0, 6.28, 4)[:, None]))
    w = (w - np.log(P)) * np.minimum(1, t * fast / 20) - np.log(P) * (1 - np.minimum(1, t * fast / 20))
    s = (1 + P) / (1 + np.exp(-w))                                  # starts at s = 1
    u, Z = history(ct, xs, P, s * xs, t)
    rhs = h(1 / s) + (1 - 1 / s) * (ct.nu * (s - 1) * xs - ct.de * Z) / (ct.H * P * xs)
    d = (u[2:] - u[:-2]) / (2 * t[1]) - rhs[1:-1]
    size = 1 + h(1 / s[1:-1])
    return (d / size).max(), (-rhs / (1 + h(1 / s))).max()


def forced(rng, kind):
    ct = draw(rng, kind, 1.5)
    P = np.exp(rng.uniform(-3, 4))
    xs = 1 / (1 + P)
    Js = ct.H * P * xs
    as_, ys = Js / ct.r, Js / ct.r * ct.al / ct.g
    fs = Js / xs
    slow = min(ct.g, ct.A, ct.r)
    amp, om, ph = rng.uniform(0, 2.5, 3), slow * np.exp(rng.uniform(-1, 3, 3)), rng.uniform(0, 6.28, 3)
    lf = lambda q: (amp[:, None] * (np.sin(np.outer(om, np.atleast_1d(q)) + ph[:, None]) - np.sin(ph)[:, None])).sum(0)
    fast = max(ct.r, ct.g, ct.A, ct.D1, fs, om.max())
    N = 1 << 17
    t = np.linspace(0, min(40 / slow, N * 0.01 / fast), N)

    def rhs(q, z):
        x, a, y = z
        J = x * fs * np.exp(lf(q)[0])
        return [ct.A * (1 - x) - ct.de * (a + y) - J, J - ct.r * a, ct.al * a - ct.g * y]

    x, a, y = solve_ivp(rhs, (0, t[-1]), [xs, as_, ys], method="LSODA", t_eval=t, rtol=1e-9, atol=1e-12, max_step=0.3 / om.max()).y
    u, Z = history(ct, xs, P, x, t)
    zz = -(x - xs + a - as_ + y - ys)
    err = abs(Z - zz).max() / abs(zz).max()
    e, v, phi, out = a / as_, y / ys, np.exp(lf(t)), []
    for q in (0.0, 1.0):
        W = xs * h(x / xs) + as_ * h(e) + q * Js / (ct.g * ys) * ys * h(v)
        sup = Js * (h(phi) - (1 - q) * h(e) - q * h(v))
        for V in (W + Js * u, W):
            step = np.diff(V) - (sup[1:] + sup[:-1]) / 2 * t[1]
            blk = step[: len(step) // 256 * 256].reshape(-1, 256).sum(1)       # over 256 steps, to average rounding
            out.append(blk.max() / (256 * t[1] * Js * (1 + h(phi).max())))
    return max(out[0], out[2]), max(out[1], out[3]), err


def network(rng, kinds, n):
    """equilibrium first: x* prescribed, then W is scaled so that it is one"""
    C = [draw(rng, rng.choice(list(kinds)), 1.2) for _ in range(n)]
    xs = np.exp(-rng.exponential(1.0, n)) * 0.98
    P = 1 / xs - 1
    Js = np.array([c.H for c in C]) * P * xs
    as_ = Js / np.array([c.r for c in C])
    ys = as_ * np.array([c.al / c.g for c in C])
    WA, WI = (rng.exponential(1, (n, n)) * (rng.random((n, n)) < 0.7) + 1e-3 for _ in range(2))
    if rng.random() < 0.4:
        WA = WA * 0
    s = Js / (xs * (WA @ as_ + WI @ ys))
    return C, xs, P, Js, as_, ys, WA * s[:, None], WI * s[:, None]


def run(rng, kinds):
    n = rng.integers(1, 4)
    C, xs, P, Js, as_, ys, WA, WI = network(rng, kinds, n)
    al, r, g, A, de = (np.array([getattr(c, k) for c in C]) for k in ("al", "r", "g", "A", "de"))
    fast = max(max(r), max(g), max(A), max(c.D1 for c in C), (WA @ as_ + WI @ ys).max())
    T1, T = 15 / fast * rng.uniform(1, 6), 0
    T = T1 + 40 / min(r.min(), g.min(), A.min())
    N = 1 << 16
    T = min(T, N * 0.02 / fast)
    t = np.linspace(0, T, N)
    dt = t[1]
    amp, om, ph = rng.uniform(0, 3, n), rng.uniform(0.05, 1, n) * fast, rng.uniform(0, 6.28, n)
    fs = WA @ as_ + WI @ ys

    def rhs(q, z):
        x, a, y = z.reshape(3, n)
        f = fs * np.exp(amp * np.sin(om * q + ph) - amp * np.sin(ph)) if q < T1 else WA @ a + WI @ y
        J = x * f
        return np.r_[A * (1 - x) - de * (a + y) - J, J - r * a, al * a - g * y]

    z0 = np.r_[xs, as_, ys]
    i1 = np.searchsorted(t, T1)
    s1 = solve_ivp(rhs, (0, T1), z0, method="LSODA", t_eval=t[:i1], rtol=1e-10, atol=1e-13, max_step=0.2 / fast)
    s2 = solve_ivp(rhs, (T1, T), solve_ivp(rhs, (0, T1), z0, method="LSODA", rtol=1e-10, atol=1e-13, max_step=0.2 / fast).y[:, -1],
                   method="LSODA", t_eval=t[i1:], rtol=1e-10, atol=1e-13)
    x, a, y = np.c_[s1.y, s2.y].reshape(3, n, -1)
    # weights: row sums of beta equal column sums
    bA, bI = xs[:, None] * WA * as_, xs[:, None] * WI * ys
    M = (bA + bI) / Js[:, None]                                    # row sums 1
    w, v = np.linalg.eig(M.T)
    mvec = np.abs(v[:, np.argmin(abs(w - 1))].real)
    c = mvec / Js
    Qy = c @ bI
    V, U, V1, U1 = np.zeros((4, N))
    G = lambda q, q0: q0 * h(q / q0)
    err = 0
    for i, ct in enumerate(C):
        V1 += c.mean() * (G(x[i], xs[i]) + G(a[i], as_[i])) + (c.mean() * bI.sum(0)[i]) / (g[i] * ys[i]) * G(y[i], ys[i])
        V += c[i] * (G(x[i], xs[i]) + G(a[i], as_[i])) + Qy[i] / (g[i] * ys[i]) * G(y[i], ys[i])
        u, Z = history(ct, xs[i], P[i], x[i], t)
        zz = -(x[i] - xs[i] + a[i] - as_[i] + y[i] - ys[i])
        err = max(err, abs(Z - zz).max() / (abs(zz).max() + 1e-9))
        U += c[i] * Js[i] * u
        U1 += c.mean() * Js[i] * u
    k = i1 + 2
    out = []
    for W in (V + U, V1 + U1):
        d = np.diff(W[k:])
        out.append(d.max() / dt / fast / W[k:].max())
    end = np.abs(np.r_[x[:, -1] / xs, a[:, -1] / as_, y[:, -1] / ys] - 1).max()
    return out[0], out[1], err, end


if __name__ == "__main__":
    kinds, seed, num = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = np.random.default_rng(seed)
    Z = np.array([free(rng, rng.choice(list(kinds))) for _ in range(10 * num)])
    print("cases %s, %d arbitrary courses of x" % (kinds, 10 * num))
    print("  largest U' - bound, relative                     %.1e   (above 1e-4: %d)" % (Z[:, 0].max(), (Z[:, 0] > 1e-4).sum()))
    print("  control without U                                %.1e   (above 1e-4: %d)" % (Z[:, 1].max(), (Z[:, 1] > 1e-4).sum()))
    F = np.array([forced(rng, rng.choice(list(kinds))) for _ in range(num)])
    print("%d forced cities, two extreme values of q each" % num)
    print("  representation by K, largest relative error      %.1e" % F[:, 2].max())
    print("  largest excess over the supply                   %.1e   (above 1e-6: %d)" % (F[:, 0].max(), (F[:, 0] > 1e-6).sum()))
    print("  control without U                                %.1e   (above 1e-6: %d)" % (F[:, 1].max(), (F[:, 1] > 1e-6).sum()))
    R = np.array([run(rng, kinds) for _ in range(num)])
    print("%d networks, 1 to 3 cities" % num)
    print("  largest increase rate of V / (V * fastest rate)  %.1e   (above 1e-7: %d)" % (R[:, 0].max(), (R[:, 0] > 1e-7).sum()))
    print("  control with equal c_i                           %.1e   (above 1e-7: %d)" % (R[:, 1].max(), (R[:, 1] > 1e-7).sum()))

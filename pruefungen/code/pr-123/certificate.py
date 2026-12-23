"""Condition (M) for cities drawn in RAW rates (births separate).  K comes from matrix exponentials of the model, not from a formula.
Also a necessary condition that does not use the certificate at all: nu - de Re K^(i w) >= 0 for all w (small deviations, P -> 0)."""
import sys
import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize
from certificate_rows import row

rng = np.random.default_rng(int(sys.argv[1]))
N = int(sys.argv[2])


def draw(n, w):
    r = np.exp(rng.uniform(-w, w, (6, n)))
    r[1] *= rng.random(n) > 0.25
    r[5] *= rng.random(n) > 0.5
    r[3] *= rng.random(n) > 0.05
    j = rng.random(n) < 0.3                       # push onto the edges of (b)
    lim = np.where(rng.random(n) < 0.5, 5 / 6, 0.5)
    r[3] = np.where(j, np.maximum(lim * r[4] * (1 + 1e-12) - r[5], r[1]), r[3])
    return r


def certificate(r):
    """c + 2 d and the smallest margin of  C + D + de K / H  relative to its size"""
    al, ka, ga, nu, de, mu = r
    k_, g, n = ka + mu, ga + mu, nu + mu
    m, Gam = al + g, g * (al + k_) / (al + g)
    H, D0, D1 = Gam * (n + de) / (Gam + de), m * (Gam + de), m + k_ + de
    M = np.array([[-(k_ + de), g - k_], [-al, -m]])             # (z, y) driven by x with (n - k_, -al)
    ev = np.linalg.eigvals(M)
    slow = -ev.real.max()
    # graded time grid, propagated by matrix exponentials
    T = 30 / slow
    ts = np.r_[0, np.geomspace(1e-4 / D1, T, 400)]
    if abs(ev.imag).max() > 0:
        ts = np.linspace(0, T, 6000)
    B = np.array([[n - k_, 0.0], [-al, 0.0]])
    B[:, 1] = [0.0, 1.0]                                         # second column: response to delta in y, gives (g - k_) G
    out = np.empty((len(ts), 2, 2))
    out[0] = B
    cur, E, old = B, None, None
    for i in range(1, len(ts)):
        dt = ts[i] - ts[i - 1]
        if E is None or abs(dt - old) > 1e-9 * dt:
            E, old = expm(M * dt), dt
        cur = E @ cur
        out[i] = cur
    K = out[:, 0, 0]
    need = -de * K / H
    if k_ >= g:
        if n >= k_:
            C = D = np.zeros_like(ts)
            c = 0.0
        else:

            # phi = K for n - k_ = 1 and without the drive of y: transform (L + m)/denominator
            phi = np.array([(expm(M * t) @ [1.0, 0.0])[0] for t in ts])
            C, D = de / H * (k_ - n) * phi, np.zeros_like(ts)
            c = de / H * (k_ - n) * (np.linalg.solve(-M, [1.0, 0.0]))[0]
        d = 0.0
    else:
        G = out[:, 0, 1] / (g - k_)
        phi = (K + m * (Gam - k_) * G) / (n - k_) if n > k_ * (1 + 1e-9) else np.zeros_like(ts)
        p1 = D0 / D1
        C = de / H * m * (Gam - k_) * (np.exp(p1 * ts) * G).max() * np.exp(-p1 * ts)
        c = C[0] / p1
        D = de / H * (n - k_) * np.maximum(-phi, 0)
        d = np.trapezoid(D, ts)
    gap = C + D - need
    size = abs(C) + abs(D) + abs(need) + 1e-300
    return c + 2 * d, (gap / size).min()


def freq(r):
    """min over w of (n - de Re K^(i w)) / H, closed form in w^2 on a grid of w, vectorised"""
    al, ka, ga, nu, de, mu = r
    k_, g, n = ka + mu, ga + mu, nu + mu
    m = al + g
    w = np.concatenate([[0], np.geomspace(1e-3, 1e3, 90)])[:, None] * np.sqrt(m * (g * (al + k_) / m + de))
    L = 1j * w
    det = (L + k_ + de) * (L + m) + al * (g - k_)
    Kh = ((n - k_) * (L + m) - al * (g - k_)) / det
    H = n - de * Kh[0].real
    return (n - de * Kh.real).min(0) / H


top = {"a": 0, "b": 0}
low, cnt = 9, 0
for _ in range(N):
    while True:
        r = draw(1, rng.choice([1, 3, 6]))[:, 0]
        a, b = row(*r)
        if a or b:
            break
    q, gap = certificate(r)
    top["a" if a else "b"] = max(top["a" if a else "b"], q)
    low, cnt = min(low, gap), cnt + 1
print("%d cities: largest c + 2 d  (a) %.6f  (b) %.6f,  smallest relative margin of C + D >= -de K/H: %.1e" % (cnt, top["a"], top["b"], low))

tot, worst = 0, 9.0
for w in (1, 3, 6):
    for _ in range(N // 10):
        r = draw(20000, w)
        a, b = row(*r)
        r = r[:, a | b]
        v = freq(r)
        tot, worst = tot + r.shape[1], min(worst, v.min())
r = draw(200000, 3)
a, b = row(*r)
o = r[:, ~(a | b)]
print("necessary condition nu >= de Re K^(iw): smallest value/H %.1e over %d cities in (a), (b).  Control outside: %d of %d negative"
      % (worst, tot, (freq(o) < -1e-9).sum(), o.shape[1]))

# climb: maximise c + 2 d along the edges of (b), nu smallest allowed, over the remaining rates
best = [0, 0]
for i in range(max(8, N // 50)):
    j = i % 2
    def rates(z):
        al, ka, ga, de = np.exp(np.clip(z, -14, 14))
        return np.array([al, ka, ga, max([5 / 6, 0.5][j] * de * (1 + 1e-12), ka), de, 0.0])
    def f(z):
        q = rates(z)
        return -certificate(q)[0] if row(*q)[1] else 0.0
    while True:
        z = rng.uniform(-2, 2, 4) + [0, -3 * rng.random(), 0, -4 * j]
        if f(z) < 0:
            break
    best[j] = max(best[j], -minimize(f, z, method="Nelder-Mead", options=dict(maxfev=150)).fun)
print("climbing along the edges of (b): largest c + 2 d  %.5f (5 de = 6 nu)  %.5f (de = 2 nu, 50 de <= al + ga)" % tuple(best))

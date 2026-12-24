"""Reviewer's attack on inequality (5) of SATZ.md (PR 237): Q(y) <= Q(f), Q(v) = ln<v> - <ln v>.

The wave y = exp(Fourier sum) with period 2 pi is chosen, everything else follows: protected part Z from the
transfer function gamma P^(ikw), x = 1 - y - Z > 0, inflow f = (y' + gamma y)/x > 0. Minimise (Q(f) - Q(y))/Q(y).
Kinds: states (two protected states, any rates), step2 (E h(D) = 2 h(0), one city of theorem 2, open question),
three (control: three stages with long immunity).
"""
import sys
import warnings
import numpy as np
from scipy.optimize import minimize

N = 256
t = 2 * np.pi * np.arange(N) / N
k = np.arange(N // 2 + 1)
warnings.simplefilter("ignore")


def phat(kind, q, lam):
    if kind == "states":
        e, c, d = np.exp(q[:3])
        return (lam + d + c) / ((lam + c + e) * (lam + d))
    if kind == "three":
        d = np.exp(q[0])
        return (1 - (d / (lam + d)) ** 3) / np.where(lam == 0, 1, lam) + (lam == 0) * 3 / d
    h0, s = np.exp(q[0]), np.exp(np.clip(q[1], -8, 1.5))  # one jump at s/h0 with E h(D) = 2 h0
    h1 = h0 * (1 + np.exp(s))
    return 1 / (lam + h0) + np.exp(-s - lam * s / h0) * (1 / (lam + h1) - 1 / (lam + h0))


def ratio(p, kind, m, qmin):
    g = np.exp(p[0])
    q = p[1:4]
    a, b = p[4:4 + m], p[4 + m:4 + 2 * m]
    j = np.arange(1, m + 1)[:, None]
    ly = (a[:, None] * np.cos(j * t) + b[:, None] * np.sin(j * t)).sum(axis=0)
    if np.ptp(ly) > 60:
        return 1e3
    y = np.exp(ly - ly.max())
    H = g * phat(kind, q, 1j * k)
    Yh = np.fft.rfft(y)
    Z = np.fft.irfft(Yh * H, N)
    dly = np.fft.irfft(1j * k * np.fft.rfft(ly), N)
    top = (y + Z).max()
    A = 1 / (1 + np.exp(-p[-1]))        # 1 - x_min
    x = 1 - A * (y + Z) / top
    f = y * (dly + g) / x
    if f.min() <= 0 or x.min() < 0.02:
        return 1e3 + max(0, -(dly + g).min())
    Qy = np.log(y.mean()) - ly.mean() + ly.max()
    Qf = np.log(f.mean()) - np.log(f).mean()
    # aliasing check: the spectrum of y must have decayed
    if abs(Yh[-20:]).max() > 1e-9 * abs(Yh[0]) or Qy < qmin:
        return 1e3 + qmin / (Qy + 1e-9)
    return (Qf - Qy) / Qy


def main(kind, seed, runs):
    rng = np.random.default_rng(seed)
    best, neg, done, big = np.inf, 0, 0, 0
    for _ in range(runs):
        m = rng.integers(1, 5)
        qmin = rng.choice([1e-3, 1e-2, 0.1, 0.5, 1])
        g = rng.uniform(0, 8)
        if kind == "three":
            g = rng.uniform(5, 9)
        q = rng.normal(size=3) * rng.choice([1, 3])
        if kind == "three":
            q[0] = rng.normal() * 0.3 - 0.8
        amp = rng.choice([0.1, 0.5, 1, 2])
        p0 = np.concatenate([[g], q, rng.normal(size=2 * m) * amp / np.tile(np.arange(1, m + 1), 2), [rng.normal()]])
        r = minimize(ratio, p0, (kind, m, qmin), method="Nelder-Mead",
                     options=dict(maxiter=5000, maxfev=5000, xatol=1e-9, fatol=1e-13, adaptive=True))
        if r.fun > 100:
            continue
        done += 1
        best = min(best, r.fun)
        neg += r.fun < -1e-7
        big += qmin >= 0.1
    print(f"{kind} seed {seed}: {done} waves minimised ({big} with Q(y) >= 0.1), smallest (Q(f)-Q(y))/Q(y) = {best:.3e}, violations: {neg}")


main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))

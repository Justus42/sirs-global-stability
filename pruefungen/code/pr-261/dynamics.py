"""Independent simulation of the age-structured SIRS model of PR 261 (floats, hint only).

Method: the renewal form.  Unknown is J on a time grid; every cohort is advanced with the exact
flow for frozen J b(a), and J is found from a predictor-corrector step (midpoint J), so the scheme is
second order and differs from the author's pulse splitting.  J* is the equilibrium of the same scheme.
"""
from multiprocessing import Pool

import numpy as np
from numba import njit

N, OM = 300, 1.0
DT = OM / N
A = (np.arange(N) + 0.5) * DT


@njit(cache=True)
def flow(i, r, lam, g, w):
    """exact flow of i' = lam (1-i-r) - g i, r' = g i - w r over DT: Taylor series on substeps"""
    m = int((lam + g + w) * DT * 4) + 1
    d = DT / m
    for _ in range(m):
        ti, tr, c = i, r, 1.0
        si, sr = i, r
        for k in range(1, 11):
            ti, tr, c = (lam * (c - ti - tr) - g * ti) * d / k, (g * ti - w * tr) * d / k, 0.0
            si += ti
            sr += tr
        i, r = si, sr
    return i, r


@njit(cache=True)
def out(J, b, g, w, h):
    i = r = tot = 0.0
    for k in range(N):
        i, r = flow(i, r, J * b[k], g[k], w[k])
        tot += h[k] * i * DT
    return tot


def equilibrium(b, g, w, h):
    grid = np.exp(np.linspace(-14, 8, 200))
    phi = np.array([out(J, b, g, w, h) / J for J in grid])
    R0 = out(1e-9, b, g, w, h) / 1e-9
    mono = bool(np.all(np.diff(phi) < 1e-9))
    if R0 <= 1:
        return R0, None, mono
    lo, hi = 1e-9, 1e5
    for _ in range(100):
        m = np.sqrt(lo * hi)
        lo, hi = (m, hi) if out(m, b, g, w, h) > m else (lo, m)
    return R0, lo, mono


@njit(cache=True)
def run(b, g, w, h, i0, r0, T):
    i, r = i0.copy(), r0.copy()
    ni, nr = np.zeros(N), np.zeros(N)
    J = np.sum(h * i) * DT
    Jh, Js = J, np.zeros(int(T * N))
    for n in range(len(Js)):
        for _ in range(3):
            for k in range(N):
                ci, cr = (i[k - 1], r[k - 1]) if k else (0.0, 0.0)
                ni[k], nr[k] = flow(ci, cr, Jh * b[k], g[k], w[k])
            Jh = 0.5 * (J + np.sum(h * ni) * DT)
        i[:], r[:] = ni, nr
        J = np.sum(h * i) * DT
        Js[n] = J
    return Js


def window(lo, hi, v=1.0, base=0.0):
    return np.where((A > lo) & (A < hi), v, base)


def report(name, b, g, w, h, R0, T=40, start="few"):
    r00, _, _ = equilibrium(b, g, w, h)
    h = h * R0 / r00
    R, Js, mono = equilibrium(b, g, w, h)
    i0, r0 = np.full(N, 1e-3), np.zeros(N)
    if start == "narrow":
        i0 = window(0.90, 0.92, 0.5)
    if start == "most":
        i0, r0 = np.full(N, 0.2), np.full(N, 0.75)
    X = run(b, g, w, h, i0, r0, T)
    if Js is None:
        return (f"{name:52} R0 {R:.4f}  no J*;  J at T/2 {X[len(X)//2]:.2e}, at T {X[-1]:.2e}")
    pos = X > 1e-300
    first = 0 if pos.all() else (np.max(np.nonzero(~pos)[0]) + 1) / N
    x = np.abs(np.log(X[int((first + 1) * N) + 2:] / Js))
    M = np.array([x[k:k + N + 1].max() for k in range(0, len(x) - N, N // 10)])
    return (f"{name:52} R0 {R:.4f}  Phi falls {mono}  J>0 for all t>{first:.2f}  M first {M[0]:.2e} "
            f"last {M[-1]:.2e}  largest rise of M {max(0, np.diff(M).max()):.1e}")


def cases():
    one = np.ones(N)
    for w0 in (0.05, 1.0, 10.0):
        for R0 in (1.02, 3.0, 30.0):
            yield (f"g = 2w, b early, h late window, w = {w0}", window(0, .1), 2 * w0 * one, w0 * one,
                   window(.9, 1), R0, 300 if R0 < 2 else 30)
    sw = np.where(A < .4, 0.0, 30.0)
    three = window(0, .03) + 5 * window(.4, .43) + window(.8, .83)
    yield "w = g = 0 until 0.4, then w = 30, g = 60", window(.1, .5, 1, .01), 2 * sw, sw, window(.3, .8), 8.0, 30
    yield "three windows of b, w = 20, g = 40", three, 40 * one, 20 * one, window(.44, .5) + .1, 10.0, 30
    yield "same, start with 95 % infected or immune", three, 40 * one, 20 * one, window(.44, .5) + .1, 10.0, 30, "most"
    yield ("start: only ages .90-.92 infected; b (0,.1), h (.9,1)", window(0, .1), .1 * one, .05 * one,
           window(.9, 1), 5.0, 60, "narrow")
    for T in (40, 160):
        yield f"R0 = 1, T = {T}", one, 2 * one, one, one, 1.0 - 1e-9, T
    yield "R0 = 0.9", one, 2 * one, one, one, 0.9, 40


def profile(J, b, g, w):
    i, r, ci, cr = np.zeros(N), np.zeros(N), 0.0, 0.0
    for k in range(N):
        ci, cr = flow(ci, cr, J * b[k], g[k], w[k])
        i[k], r[k] = ci, cr
    return i, r


def control(T=150):
    """Positive control, g = 100 w: Phi rises somewhere, so M must fail to reach 0 for some start."""
    g, w, h = np.full(N, 33.0), np.full(N, .33), np.where(np.arange(N) >= 290, 1.0, 0.0)
    b = np.where(np.arange(N) < 180, .33, 0.0)
    b[180:182], b[290:] = 1500.0, .033
    grid = np.exp(np.linspace(-4, 8, 400))
    phi = np.array([out(J, b, g, w, h) / J for J in grid])
    k = np.argmax(np.diff(phi) > 0)                 # first local minimum of Phi
    m = k + np.argmax(phi[k:])                      # following local maximum
    h = h / (0.5 * (phi[k] + phi[m]))
    sg = np.sign(phi - 0.5 * (phi[k] + phi[m]))
    roots = grid[:-1][np.diff(sg) != 0]
    ends = [run(b, g, w, h, *profile(J0, b, g, w), T)[-1] for J0 in (roots[0] / 2, roots[-1] * 2)]
    return f"CONTROL g = 100 w: Phi rises by {phi[m] / phi[k] - 1:.1e}, equilibria J near {np.round(roots, 2)}, two starts end at J = {ends[0]:.3f} and {ends[1]:.3f}"


def go(c):
    return report(*c)


if __name__ == "__main__":
    out(1.0, *[np.ones(N)] * 4)
    with Pool(4) as P:
        for line in P.imap(go, cases()):
            print(line, flush=True)
    print(control())

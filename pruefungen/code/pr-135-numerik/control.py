"""Task 4: follow the wave while the death rates of M are changed towards condition (Z), muS <= 2 q1.

Raw rates and weights as given, only the named rates of M change; the period is free.
Pseudo-arclength continuation in (a, b, T, log factor), so folds do not stop it.
Usage: control.py infected|susceptible N max_steps
  infected:     muI and muR of M times factor        (factor > 1)
  susceptible:  muS of M divided by factor           (factor > 1)
"""
import sys

import mpmath as mp
import numpy as np

from fourier import LD, Pair, Problem, initial, solve
from model import conditions, load

path, N, maxsteps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
n, M0, C, wM, wC = load()


def rates(lam):
    M = dict(M0)
    f = mp.exp(mp.mpf(float(lam)))
    if path == "infected":
        M["muI"] *= f
        M["muR"] *= f
    else:
        M["muS"] /= f
    return M


def pair_at(lam):
    return Pair(n, rates(lam), C, wM, wC)


def report(k, lam, T, a, b, pair):
    M = rates(lam)
    x, _, _ = pair.eq["M"]
    z = conditions(M, x, pair.eq["M_F"])
    x2, _, _ = pair.eq["C"]
    z2 = conditions(C, x2, pair.eq["C_F"])
    v = Problem(pair, N).parts(a, b, T)[1]
    tail = float(abs(np.fft.rfft(b))[-5:].max() / N)
    print(f"{k:3d} factor {np.exp(float(lam)):.6g}  M: muS/(2 q1) = {float(z['Z']):.4g}, (B) ratio {float(z['B']):.4g}"
          f"  C: (B) ratio {float(z2['B']):.4g}  R0 {float(1 / mp.sqrt(x * x2)):.4g}  period {float(T):.6f}"
          f"  y_M/y*: {float(v.min()):.4f} .. {float(v.max()):.4f}  tail {tail:.0e}", flush=True)
    return float(v.max() - v.min())


def full(u, lam):
    a, b, T = u[:N].astype(LD), u[N:2 * N].astype(LD), LD(u[2 * N])
    return Problem(pair_at(lam), N).residual(a, b, T).astype(float)


pair, a, b = initial(N)
a, b, T, _ = solve(pair, a, b, LD(1), verbose=False)
u, lam = np.concatenate([a, b, [T]]).astype(float), 0.0
report(0, lam, T, a, b, pair)
w = np.concatenate([np.full(2 * N, 1 / (2 * N)), [1.0], [1.0]])  # weights of the arclength
tangent = None
ds = 0.02
k = fails = 0
while k < maxsteps:
    def system(u, lam):
        prob = Problem(pair_at(lam), N)
        a, b, T = u[:N].astype(LD), u[N:2 * N].astype(LD), LD(u[2 * N])
        J = prob.jacobian(a, b, T)
        d = 1e-6
        dl = np.append((full(u, lam + d) - full(u, lam - d)) / (2 * d), 0.0)
        return prob.residual(a, b, T).astype(float), J, dl

    if tangent is None:
        _, J, dl = system(u, lam)
        t = np.append(-np.linalg.solve(J, dl), 1.0)
        tangent = t / np.sqrt((w * t * t).sum())
    X0 = np.append(u, lam)
    X = X0 + ds * tangent
    ok = False
    for it in range(8):
        r, J, dl = system(X[:-1], X[-1])
        big = np.zeros((2 * N + 2, 2 * N + 2))
        big[:-1, :-1], big[:-1, -1], big[-1] = J, dl, w * tangent
        rhs = np.concatenate([r, [0.0], [(w * tangent * (X - X0)).sum() - ds]])
        lu = np.linalg.solve(big, np.column_stack([rhs, np.eye(1, 2 * N + 2, 2 * N + 1)[0]]))
        X = X - lu[:, 0]
        size = abs(lu[:, 0]).max()
        if not np.isfinite(size) or size > 5:
            break
        if size < 1e-8:
            ok = True
            break
    if not ok:
        ds /= 2
        fails += 1
        if ds < 1e-6:
            print("step size too small, stopped")
            break
        continue
    k += 1
    t = lu[:, 1]
    t /= np.sqrt((w * t * t).sum())
    if (w * t * tangent).sum() < 0:
        t = -t
    if t[-1] * tangent[-1] < 0:
        print(f"    fold of the branch near factor {np.exp(X[-1]):.8g}")
    tangent = t
    u, lam = X[:-1], X[-1]
    h = report(k, lam, u[2 * N], u[:N].astype(LD), u[N:2 * N].astype(LD), pair_at(lam))
    if h < 0.02:
        print("the wave has shrunk into the equilibrium")
        break
    if it <= 3:
        ds = min(ds * 1.5, 0.3)

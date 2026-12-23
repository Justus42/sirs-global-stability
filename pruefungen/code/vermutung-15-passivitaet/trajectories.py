"""Simulation, a hint only: does a trajectory of the original model settle at the paper's endemic equilibrium?

Rates in the range of theorems 1 and 2, half of the sets the most weakly damped of 60 draws; starts with almost nobody infected,
nobody immune, nobody susceptible, or anywhere.  Positive control: three infectious stages in a chain (exact counterexample of
infektionsverlauf/SATZ.md, section 5), where the same code must report "does not settle".     Usage: SEED SECONDS
"""
import sys
import time
from collections import Counter

import numpy as np
from scipy.integrate import solve_ivp

import attack_ranges as ar
from model import F, Reduced

rng = np.random.default_rng(int(sys.argv[1]))
END = time.time() + float(sys.argv[2])


def settles(field, jac, eq, start, horizon, logs=True, steps=400):
    s = solve_ivp(field, (0, horizon), start, method='LSODA', jac=jac, rtol=1e-9, atol=1e-13, max_step=horizon / steps, t_eval=np.linspace(.9, 1, 40) * horizon)
    if not s.success or not np.isfinite(s.y).all():
        return None
    if logs:
        s.y[1:] = np.exp(np.minimum(s.y[1:], 300))
    return bool(np.abs(s.y / eq[:, None] - 1).max() < 1e-3)


def chain(rates_, start_shift):
    """stages with rates r, infectivity b, immunity loss 1; x + sum I + z = 1"""
    b, r = rates_
    n = len(r)
    xs = 1 / sum(bi / ri for bi, ri in zip(b, r))
    J = (1 - xs) / (1 + sum(1 / ri for ri in r))
    eq = np.array([xs] + [J / ri for ri in r])

    def f(t, Y):
        x, I = Y[0], Y[1:]
        inf = x * (b @ I)
        return np.r_[1 - x - I.sum() - inf, np.r_[inf, r[:-1] * I[:-1]] - r * I]
    start = eq * (1 + start_shift * np.arange(1, n + 2))
    return settles(f, None, eq, start, 3000., False)


C = Counter()
b, r = np.array([321., 0, 0]), np.array([300., 1, 1])
print('control, three stages settle:', chain((b, r), .01), '(must be False)')
b, r = np.array([1.5, 1.5, 1.5]), np.array([3., 3, 3])
print('control, three equal stages settle:', chain((b, r), .1), '(must be True)')

while time.time() < END:
    side = 'k>=g' if rng.random() < .7 else 'k<g'
    best = None
    for _ in range(60 if rng.random() < .5 else 1):
        par = ar.draw(rng, side, (1, 2, 4))
        ex = np.exp(rng.uniform(np.log(.02), np.log(300)))
        M = Reduced(par, F(1 + ex), F(float(rng.choice([0, 1, rng.random()]))))
        if not ar.covered(M, par):
            continue
        p = [float(t) for t in par]
        bA, bI = float(M.bA), float(M.bI)
        S, A, I = (float(t) for t in M.eq)
        al, ka, ga, de, nu, mu = p
        JJ = bA * A + bI * I
        L = np.array([[-JJ - mu - nu - de, -bA * S - de, -bI * S - de], [JJ, bA * S - al - ka - mu, bI * S], [0, al, -ga - mu]])
        ev = np.linalg.eigvals(L)
        if ev.real.max() >= 0:
            print('UNSTABLE', p, float(M.R0))
        score = (-ev.real).min() / max(1e-300, abs(ev[np.argmax(ev.real)].imag) + 1e-3 * abs(ev).max())
        if best is None or score < best[0]:
            best = score, M, p, bA, bI, (-ev.real).min(), abs(ev).max()
    if best is None or best[6] / best[5] > 1e6:
        continue
    _, M, p, bA, bI, slow, _ = best
    al, ka, ga, de, nu, mu = p
    eq3 = np.array([float(t) for t in M.eq])

    # A and I as logarithms: between two waves they can fall below 1e-1000, far below any absolute tolerance
    stop = time.time() + 4
    def field(t, Y):
        if time.time() > stop:
            raise TimeoutError
        S, lA, lI = Y
        A, I, up = np.exp(min(lA, 9)), np.exp(min(lI, 9)), np.exp(min(lI - lA, 600)) if bI else 0.
        return [mu - (bA * A + bI * I) * S - (mu + nu) * S + de * (1 - S - A - I),
                bA * S + bI * S * up - (al + ka + mu), al * np.exp(min(lA - lI, 600)) - (ga + mu)]

    def jac(t, Y):
        S, lA, lI = Y
        A, I, up, dn = (np.exp(min(t, 600)) for t in (lA, lI, lI - lA, lA - lI))
        up *= bI > 0
        return [[-bA * A - bI * I - mu - nu - de, -(bA * S + de) * A, -(bI * S + de) * I],
                [bA + bI * up, -bI * S * up, bI * S * up], [0, al * dn, -al * dn]]
    kind = rng.integers(4)
    Y = rng.dirichlet(np.ones(4))
    if kind == 0:
        Y[1:3] *= 1e-7
    if kind == 1:
        Y[3] = 0
    if kind == 2:
        Y[0] = 0
    Y /= Y.sum()
    try:
        start = np.r_[Y[0], np.log(Y[1:3])]
        horizon = 40 / slow + 200 / (al + ka + mu)
        ok = settles(field, jac, eq3, start, horizon)
        if not ok:                                         # R0 near 1: the return from a deep trough can outlast the horizon
            C[side, 'needed the longer second run'] += 1
            stop = time.time() + 20
            ok = settles(field, jac, eq3, start, 10 * horizon, steps=20000)
    except TimeoutError:
        ok = None
    C[side, 'integrator failed' if ok is None else 'settled' if ok else 'NOT settled'] += 1
    if ok is False:
        print('NOT SETTLED', [float(f'{t:.4g}') for t in p], float(M.R0), float(M.q), 'start', kind, Y, 'slowest', slow, 'eq', eq3)
for key in sorted(C):
    print(*key, C[key])

"""Section 4 (R0 <= 1), section 5 and trajectories, independent code.  Floating point: hints, not proofs.

usage: python3 threshold.py {max|local|run} [seed]
max    the maximum of the five terms: every term that is the largest and positive must have negative derivative.
       Constants eta, K1, K2, k1, k2 come from explicit bounds.  Networks with R0 = 1 exactly (up to rounding) or below.
       Controls: K1 far too small; muR > muI with nu > gamma and assumption 2 otherwise kept (only reported)
local  largest real part of the linearisation at the endemic equilibrium, arbitrary death rates (no (K)).
       Control: saturation slope allowed up to 3 instead of <= 1
run    trajectories under assumption 2, R0 in {0.9, 1.05, 1.5, 4, 30}, half of the starts with y about 1e-8"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

mode = sys.argv[1]
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 11)
lg = lambda s, *n: np.exp(rng.normal(size=n) * s)


def network(ordered=True, spread=1.2, closed=.25, badswap=False):
    n = int(rng.integers(1, 6))
    g, d, nu = lg(spread, n), lg(spread, n), lg(spread, n) * (rng.random(n) < .75)
    m = lg(spread, n)
    if ordered:
        mI, mR = m + lg(spread, n) * (rng.random(n) < .7), m + lg(spread, n) * (rng.random(n) < .7)
        sw = (nu > g) & ((mR < mI) if badswap else (mR > mI))
        mI, mR = np.where(sw, mR, mI), np.where(sw, mI, mR)
        cl = rng.random(n) < closed
        m, mI, mR = np.where(cl, 0, m), np.where(cl, 0, mI), np.where(cl, 0, mR)
    else:
        mI, mR = lg(spread, n), lg(spread, n)
    W = lg(1.2, n, n) * (rng.random((n, n)) < .5)
    for i in range(n):
        W[i, (i + 1) % n] += lg(1.)[()]
    den = m * (d + mR) + nu * mR
    x0 = np.where(m > 0, m * (d + mR) / np.where(m > 0, den, 1), d / (d + nu))
    z0 = nu * x0 / (d + mR)
    return n, g, d, nu, m, mI, mR, W, x0, z0


def r0(W, x0, r):
    return max(abs(np.linalg.eigvals(x0[:, None] * W / r[None, :])))


def endemic(n, g, d, nu, m, mI, mR, W, x0, sat):
    r, e, a = g + mI, d + mR, m + nu
    T = np.where(m > 0, (e * r - d * g) / np.where(m > 0, a * e - d * nu, 1), (g + d) / (d + nu))
    y = x0 / T
    for _ in range(200000):                                    # monotone iteration from above
        F = W @ sat(y)
        new = x0 * F / (r + T * F)
        if np.max(abs(new - y) / y) < 1e-14:
            break
        y = new
    x = x0 - T * y
    return x, y, (g * y + nu * x) / e


if mode == 'max':
    for control in ('ok', 'small_K1', 'swap'):
        bad = cnt = nets = 0
        while nets < 3000:
            n, g, d, nu, m, mI, mR, W, x0, z0 = network(badswap=control == 'swap')
            if control == 'swap' and not np.any((nu > g) & (mR > mI)):
                continue
            nets += 1
            r, e, a = g + mI, d + mR, m + nu
            W = W / r0(W, x0, r) * rng.choice([1, 1, .9, .3])
            ev, U = np.linalg.eig(x0[:, None] * W / r[None, :])
            v = abs(U[:, np.argmax(ev.real)].real) / r         # sum_j x0 W v <= r v
            b = e - a
            s = np.where(nu > 0, (-b + np.sqrt(b * b + 4 * nu * d)) / np.where(nu > 0, 2 * nu, 1), d / np.where(nu > 0, 1, b))
            s = np.where(m == 0, 1., s)
            lam = np.where(m == 0, 0., a - s * nu)
            G, ds = r - s * g - lam, d / s
            eta = .5 * min(1, np.min(ds / (a + ds + 1e-300)), 1) * np.ones(n)
            K1 = 2 / np.min(eta * v)
            if control == 'small_K1':
                K1 *= .01
            K2 = 2 * K1 * np.max(ds / (a + ds)) + 1
            k1 = .5 * np.min(np.where(m > 0, lam / (np.maximum(G, 0) * v + 1e-300), 1e9))
            k1 = min(k1, 1e6)
            k2 = .25 * np.min((a + ds) / (ds / k1 + ds * v + r * v))
            N = 200
            amp = np.exp(rng.normal(size=(N, n, 3)) * rng.choice([.1, 1, 3], size=(N, 1, 1)))
            x, y, z = x0 * amp[..., 0], v * amp[..., 1] * lg(4, N, 1), (z0 + (nu == 0) * .3) * amp[..., 2]
            S = x + y + z
            for q in (x, y, z):
                q[:] = np.where(m == 0, q / S, q)
            c = lg(1, n)
            F = (y / (1 + c * y)) @ W.T
            dx, dy, dz = m - a * x + d * z - x * F, x * F - r * y, g * y + nu * x - e * z
            Q, dQ = (x - x0) + y + s * (z - z0), dx + dy + s * dz
            Q, dQ = np.where(m == 0, 0, Q), np.where(m == 0, 0, dQ)
            A = np.stack([y / v, K1 * (x - x0 + eta * y), K2 * Q, -k1 * Q, -k2 * (x - x0)])
            dA = np.stack([dy / v, K1 * (dx + eta * dy), K2 * dQ, -k1 * dQ, -k2 * dx])
            M = A.max(axis=(0, 2), keepdims=True)
            top = (A >= M * (1 - 1e-13)) & (M > 0)
            bad += np.any(top & (dA >= 0))
            cnt += N
        print(f'max {control}: {nets} networks, {cnt} states, networks where the largest term does not fall: {bad}')

if mode == 'local':
    for control in (False, True):
        worst, nets, bad = -9., 0, 0
        while nets < 30000:
            n, g, d, nu, m, mI, mR, W, x0, z0 = network(ordered=False, spread=2.)
            r, e, a = g + mI, d + mR, m + nu
            T = (e * r - d * g) / (a * e - d * nu)
            X = x0 * rng.uniform(.001, .999, n)                # equilibrium first, W scaled to it
            Y = (x0 - X) / T
            b = W * lg(1, n)                                   # share of j in the pressure on i, up to scale
            b = b / b.sum(1, keepdims=True) * (r * Y / X)[:, None]
            eps = rng.uniform(0, 1, (n,)) * (3 if control else 1)
            Fs, I, D = np.diag(r * Y / X), np.eye(n), np.diag
            JF = X[:, None] * b * eps[None, :] / Y[None, :]
            J = np.block([[-D(a) - Fs, -JF, D(d)], [Fs, JF - D(r), 0 * I], [D(nu), D(g), -D(e)]])
            q = max(np.linalg.eigvals(J).real / 1) / min(1, min(a), min(r), min(e))
            worst = max(worst, q)
            bad += q > 1e-9
            nets += 1
        print(f'local{" control" if control else ""}: {nets} networks, unstable {bad}, largest relative real part {worst:.1e}')

if mode == 'run':
    res = {}
    for k in range(400):
        n, g, d, nu, m, mI, mR, W, x0, z0 = network(spread=.8)
        r, e, a = g + mI, d + mR, m + nu
        target = [.9, 1.05, 1.5, 4, 30][k % 5]
        W = W * target / r0(W, x0, r)
        c = lg(1, n)
        sat = [lambda y: y / (1 + c * y), lambda y: np.minimum(y, 1 / c), lambda y: y][k % 3]
        X, Y, Z = endemic(n, g, d, nu, m, mI, mR, W, x0, sat) if target > 1 else (x0, 0 * x0, z0)
        s = lg(1.5, 3, n) * np.array([x0, x0, x0])
        if k % 2:
            s[1] = 0
            s[1, rng.integers(n)] = 1e-8
        s = np.where(m == 0, s / s.sum(0), s)

        def rhs(t, u):
            x, y, z = u.reshape(3, n)
            J = x * (W @ sat(np.maximum(y, 0)))
            return np.concatenate([m - a * x + d * z - J, J - r * y, g * y + nu * x - e * z])
        o = solve_ivp(rhs, (0, 3000), s.ravel(), method='LSODA', rtol=1e-9, atol=1e-13)
        err = np.max(abs(o.y[:, -1] - np.concatenate([X, Y, Z])))
        res.setdefault(target, []).append(err)
    for t in sorted(res):
        print(f'run R0 = {t}: {len(res[t])} trajectories, largest distance to the predicted limit at t = 3000: {max(res[t]):.1e}')

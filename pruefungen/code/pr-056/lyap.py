"""Derivative of the Lyapunov functions of PR 56 (parts A and B), computed from the ORIGINAL model by the chain rule.

python lyap.py A seed            part A, one recovery rate per city, nu/rho from 1e-3 to 1e6 and nu = rho
python lyap.py B seed            part B, SAIRS networks with cities of all covered kinds mixed
python lyap.py A|B seed control  controls: a wrong function must be caught
"""
import sys
import numpy as np
from net import general, sairs, states, irreducible

dG = lambda q, qs, dq: (1 - qs / q) * dq                                       # d/dt of q - q* - q* ln(q/q*)


def weights(N, x, I):
    """Scaled quantities, c with balanced row and column sums, v, F."""
    X = N.X
    xs, Is, W = x / X, I / X[N.city], N.W * X[N.city]
    be = xs[:, None] * W * Is
    P = be @ N.S
    A = np.diag(P.sum(1)) - P
    c = np.linalg.svd(A.T)[2][-1]
    c = np.abs(c) / np.abs(c).max()
    J = P.sum(1)
    F = N.out * Is
    Q = c @ be
    pi = N.T.T * Is / F[:, None]                                               # pi[q, p]
    v = np.linalg.solve(np.eye(N.m) - pi.T, Q)
    v[np.abs(v) < 1e-13 * np.abs(v).max()] = 0
    return xs, Is, J, c, v, F


def partA(N, eq, Y, bad):
    x, I = eq
    xs, Is, J, c, v, F = weights(N, x, I)
    dx, dI = N.rhs(*Y)
    X = N.X
    u, w = Y[0] / X, Y[1] / X[N.city]
    du, dw = dx / X, dI / X[N.city]
    Nn, dN, Ns = w @ N.S, dw @ N.S, Is @ N.S
    rho = np.array([N.rho[N.city == i][0] for i in range(N.n)])
    A, d = N.mu + N.nu + N.de, N.de + rho + N.mu
    slow, eqc = N.nu < rho, N.nu == rho
    top = np.where(N.nu > rho, A / d, 1.)
    z, dz, zs = top - u - Nn, -du - dN, top - xs - Ns
    wt = np.where(slow, c * N.de * Ns / A, c)
    if bad == "z0":                                                            # control: true immune share instead of z
        z, dz, zs = (1 - Y[0] - Y[1] @ N.S) / X, -du - dN, (1 - x - I @ N.S) / X
    if bad == "fifth":                                                         # control: G(z) weight / 5 where nu > rho
        wt = np.where(slow, wt, wt / 5)
    ok = ((z > 0) | eqc).all(1)
    z = np.where(eqc, 1., z)
    parts = [c * dG(u, xs, du), v / F * dG(w, Is, dw), np.where(eqc, 0., wt * dG(z, zs, dz))]
    if eqc.any():                                                              # special case: k|z|, k from the text
        zz = 1 - u - Nn
        k = c * (1 + xs / u) * N.de / A                                        # smallest k the text needs at this state
        parts.append(np.where(eqc, k * np.sign(zz) * (-du - dN), 0.))
    return np.concatenate(parts, 1), ok


def partB(N, eq, Y, bad):
    x, I = eq
    n = N.n
    xs, Is, J, c, v, F = weights(N, x, I)
    dx, dI = N.rhs(*Y)
    X = N.X
    s, ds = Y[0] / X, dx / X
    a, y, da, dy = Y[1][:, :n] / X, Y[1][:, n:] / X, dI[:, :n] / X, dI[:, n:] / X
    as_, ys = Is[:n], Is[n:]
    al, ka, ga = N.T[np.arange(n), n + np.arange(n)], N.rho[:n], N.rho[n:]
    m, k1, g1, de = N.mu + N.nu, ka - N.nu, ga - N.nu, N.de                    # converted births and recovery rates
    parts = [c * dG(s, xs, ds), v / F * dG(np.c_[a, y], Is, np.c_[da, dy])]
    ok = np.ones(len(s), bool)
    for i in range(n):
        z, dz, zs = 1 - s[:, i] - a[:, i] - y[:, i], -ds[:, i] - da[:, i] - dy[:, i], 1 - xs[i] - as_[i] - ys[i]
        D, B, r, g, d = c[i] * de[i] * zs, c[i] * J[i], al[i] + k1[i] + m[i], g1[i] + m[i], de[i] + m[i]
        if k1[i] <= g1[i]:                                                     # type I
            M = as_[i] + ys[i]
            th = as_[i] / M - k1[i] * as_[i] / (k1[i] * as_[i] + g1[i] * ys[i])
            e, f = a[:, i] / as_[i], y[:, i] / ys[i]
            de_, df = da[:, i] / as_[i], dy[:, i] / ys[i]
            wz = D * M / (d * zs) * (1 / 4 if bad else 1)
            mix = (1 - th) * f + th * e
            parts.append(np.c_[th * M * D / (g * ys[i]) * dG(y[:, i], ys[i], dy[:, i]), wz * dG(z, zs, dz),
                               B / ((1 - th) * r) * (((1 - th) * df + th * de_) / mix - (1 - th) * df / f - th * de_ / e)])
            ok &= z > 0
        else:                                                                  # kappa > gamma: two severity classes
            q = al[i] + k1[i] - g1[i]
            mk, rk = np.array([al[i], k1[i] - g1[i]]) / q, np.array([g1[i], al[i] + k1[i]])
            Ak = np.c_[mk[0] * a[:, i] + y[:, i], mk[1] * a[:, i]]
            dAk = np.c_[mk[0] * da[:, i] + dy[:, i], mk[1] * da[:, i]]
            Aks = np.array([mk[0] * as_[i] + ys[i], mk[1] * as_[i]])
            # roots of (P-r1)(P-r2) = de (m1 (P-r2) + m2 (P-r1))
            P = np.roots([1, -(rk.sum() + de[i]), rk.prod() + de[i] * (mk[0] * rk[1] + mk[1] * rk[0])]).real
            for Pl in P:
                lin = lambda Q, zz: Pl / (Pl - de[i]) * (Q @ (1 - de[i] / (Pl - rk)) + zz)
                l, dl, ls = lin(Ak, z), lin(dAk, dz), lin(Aks, zs)
                cl = (Pl - de[i]) / (de[i]**2 * (mk / (Pl - rk)**2).sum() * Pl)
                lam = cl * ls / zs
                parts.append((D * lam * (1 - xs[i]) / (Pl + m[i]) * (1 - ls / l) * dl / ls)[:, None])
                ok &= l > 0
    return np.concatenate(parts, 1), ok


def drawB(rng):
    while True:
        n = rng.integers(1, 5)
        ln = lambda *s: np.exp(rng.normal(0, 1.5, s))
        al, de, mu = ln(n), ln(n), ln(n) * (rng.random(n) < .5)
        ga = ln(n)
        kind = rng.integers(0, 2, n)
        ka = np.where(kind == 0, ga * rng.random(n)**rng.choice([.2, 1, 3]), ga * (1 + ln(n)))
        nu = np.where(kind == 0, ka, ga) * rng.choice([.01, .5, .95, .9999], n)
        # condition of the text for kappa > gamma; push cities to its edge
        rhs_ = (ga - nu) * (al + ka - nu) / (ka - nu)
        de = np.where((kind == 1) & (de >= rhs_), rhs_ * rng.choice([.5, .99], n), de)
        W = lambda: ln(n, n) * (rng.random((n, n)) < .6)
        WA, WI = W() * (rng.random() < .7), W()
        if irreducible(WA + WI):
            return sairs(al, ka, ga, mu, nu, de, WA, WI, rng.random(n) * (rng.random() < .3))


def climb(rng, fun, N, eq, Y, val, rounds):
    """Local maximisation of V'/scale from the best states."""
    for _ in range(rounds):
        k = np.argsort(-val)[:20]
        full = np.c_[Y[0][k], Y[1][k], np.maximum(1 - Y[0][k] - Y[1][k] @ N.S, 1e-300)]
        Z = np.repeat(full, 20, 0) * np.exp(rng.normal(size=(400, full.shape[1])) * rng.choice([1, .3, .05], (400, 1)))
        c = np.r_[np.arange(N.n), N.city, np.arange(N.n)]
        Z = Z / (Z @ np.eye(N.n)[c])[:, c]
        Y2 = (Z[:, :N.n], Z[:, N.n:N.n + N.m])
        v2 = fun(Y2)
        Y = (np.r_[Y[0][k], Y2[0]], np.r_[Y[1][k], Y2[1]])
        val = np.r_[val[k], v2]
    return val.max()


def main(part, seed, control=False, nets=400, k=3000):
    rng = np.random.default_rng(seed)
    for bad in (["z0", "fifth"] if part == "A" else ["quarter"]) if control else [None]:
        used = hit = nstates = fast = zero = special = 0
        worst = -np.inf
        while used < nets:
            if part == "A":
                N = general(rng, True, fast=(-3, 6) if rng.random() < .7 else (-.02, .02))
            else:
                N = drawB(rng)
            N = N.scaled(1 + 10**rng.uniform(-2.5, 1.5))
            eq = N.equilibrium()
            if eq is None:
                continue
            f = partA if part == "A" else partB

            def value(Y):
                with np.errstate(all="ignore"):
                    q, ok = f(N, eq, Y, bad)
                    r = q.sum(1) / np.abs(q).sum(1)
                    away = np.abs(np.log(np.c_[Y[0] / eq[0], Y[1] / eq[1]])).max(1) > 1e-4   # closer in, only rounding is left
                return np.where(ok & away & np.isfinite(r), r, -1.)
            Y = states(rng, N, eq, k)
            val = value(Y)
            best = climb(rng, value, N, eq, Y, val, 6)
            used += 1
            nstates += int((val > -1).sum())
            hit += best > 1e-7
            worst = max(worst, best)
            r = np.array([N.rho[N.city == i].min() for i in range(N.n)])
            fast += int((N.nu > r).sum())
            special += int((N.nu == r).sum())
            zero += (weights(N, *eq)[4] == 0).any()
        print(f"part {part} seed {seed}{' CONTROL ' + bad if bad else ''}: {used} networks, {nstates} random states plus climbing, "
              f"V' > 0 in {hit} networks, largest V'/scale {worst:.2g}; cities nu > min rho: {fast}, nu = rho: {special}, "
              f"networks with a stage of weight v = 0: {zero}", flush=True)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), len(sys.argv) > 3)

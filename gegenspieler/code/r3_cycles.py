"""Round 3, part C: search for periodic orbits directly, stable or not.

Extended model: the force of infection gets the factor phi^q, where
phi = geometric mean over cities of y_i/y_i*.  q = 0 is the SIRS network, the equilibrium does not
depend on q, and for q > 0 large enough it loses stability, so cycles exist.
For given rates and amplitude A = max log phi, a boundary value problem
(collocation, scipy.solve_bvp, unknown period T and q) gives the cycle and
the q it needs.  A cycle of the original model is a zero of q(A).

Usage: python r3_cycles.py control | sweep
"""
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.integrate import solve_bvp, solve_ivp
from scipy.optimize import brentq

sys.path.insert(0, "../../numerik")
from model import equilibrium, jacobian, sample_parameters, spectral_radius


def hopf(W, gamma, delta):
    """Smallest q > 0 with a purely imaginary eigenvalue pair, its frequency and eigenvector."""
    n = len(gamma)
    xs, ys, zs = equilibrium(W, gamma, delta)
    J = jacobian(W, gamma, delta, xs, ys)
    S = np.diag(np.r_[ys, np.ones(n)])
    J = np.linalg.solve(S, J @ S)  # coordinates (log y, z)
    K = np.zeros((2 * n, 2 * n))
    K[:n, :n] = gamma[:, None] / n
    top = lambda q: np.linalg.eigvals(J + q * K).real.max()
    hi = 1e-3 * delta.min() / gamma.max()
    while top(hi) < 0:
        hi *= 1.5
        if hi > 50:
            return None
    q = brentq(top, 0, hi, xtol=1e-15, rtol=1e-12)
    ev, V = np.linalg.eig(J + q * K)
    i = np.argmax(ev.real + 1e-9 * (ev.imag > 0) * abs(ev).max())
    if ev[i].imag < 1e-9 * abs(ev).max():
        return None
    return q, ev[i].imag, V[:, i], (xs, ys, zs)


def rhs_of(W, gamma, delta, ys):
    n = len(gamma)
    us = np.log(ys)

    def f(s, q):
        u, z = s[:n], s[n:]
        y = np.exp(np.minimum(u, 5))
        Lq = np.exp(np.clip(q * (u - us[:, None]).mean(0), -50, 50))
        inc = np.stack([(W[i][:, None] * np.exp(np.minimum(u - u[i], 200))).sum(0) for i in range(n)])
        return np.vstack([(1 - y - z) * inc * Lq - gamma[:, None], gamma[:, None] * y - delta[:, None] * z])
    return f, us


def branch(W, gamma, delta, amplitudes, tol=1e-6, budget=20.0):
    """q along the family of cycles; stops when the solver fails or time is up."""
    h = hopf(W, gamma, delta)
    if h is None:
        return None
    q0, om, v, (xs, ys, zs) = h
    n = len(gamma)
    f, us = rhs_of(W, gamma, delta, ys)
    t = np.linspace(0, 1, 81)
    v = v / v[:n].mean()  # log phi is real and maximal at t = 0
    base = np.r_[us, zs][:, None]
    wave = np.real(v[:, None] * np.exp(2j * np.pi * t))
    out, prev, start = [(0.0, q0, 2 * np.pi / om)], None, time.time()
    for A in amplitudes:
        if prev is None:
            guess, p = base + A * wave, np.array([np.log(2 * np.pi / om), q0])
        else:
            guess, p, t = base + (prev.y - base) * A / A0, prev.p.copy(), prev.x
        fun = lambda s, y, p: np.exp(p[0]) * f(y, p[1])
        bc = lambda a, b, p: np.r_[a - b, f(a[:, None], p[1])[:n, 0].mean() / om, a[:n].mean() - us.mean() - A]
        with np.errstate(all="ignore"):
            r = solve_bvp(fun, bc, t, guess, p=p, tol=tol, max_nodes=6000)
        if not r.success or time.time() - start > budget:
            break
        out.append((A, r.p[1], np.exp(r.p[0])))
        prev, A0 = r, A
    return np.array(out), prev, (xs, ys, zs)


def control():
    """The cycles found must be real: compare with a second method, and with the q > 0 dynamics."""
    rng, ok = np.random.default_rng(7), 0
    for k in range(12):
        n = 1 + k % 4
        p = sample_parameters(rng, n, "slow" if k % 2 else "moderate")
        b = branch(*p, np.r_[.05, .2, .5, 1, 1.5, 2])
        if b is None:
            print("n=%d no Hopf point for q <= 50" % n)
            continue
        tab, sol, (xs, ys, zs) = b
        if sol is None:
            print("n=%d solver failed at the first amplitude" % n)
            continue
        f, us = rhs_of(*p, ys)
        A, q, T = tab[-1]
        r = solve_ivp(lambda t, s: f(s[:, None], q)[:, 0], (0, T), sol.y[:, 0], method="Radau", rtol=1e-10, atol=1e-12)
        gap = abs(r.y[:, -1] - r.y[:, 0]).max()
        ok += gap < 1e-2 * A
        print("n=%d A=%.2f: cycle needs q=%.5f (Hopf q=%.5f), period %.4g, return error after one period %.1e" % (n, A, q, tab[0, 1], T, gap))
    print("cycles confirmed by a second integrator:", ok)


def one(args):
    dist, n, topo, seed = args
    rng = np.random.default_rng([3, n, seed, len(dist), len(topo)])
    p = sample_parameters(rng, n, dist, topo)
    try:
        b = branch(*p, np.r_[.1, .3, .6, 1, 1.5, 2, 3, 4, 6, 8, 11, 15, 20, 30], budget=12)
    except (ArithmeticError, ValueError, np.linalg.LinAlgError):
        b = None
    if b is None or len(b[0]) < 2:
        return dist, n, topo, None, p
    return dist, n, topo, b[0], p


def sweep():
    jobs = [(d, n, t, s) for d in ("slow", "wide", "extreme") for n, t in
            ((2, "full"), (3, "cycle"), (3, "full"), (4, "sparse"), (6, "sparse")) for s in range(10)]
    with Pool(4) as pool:
        res = pool.map(one, jobs, chunksize=1)
    for d in ("slow", "wide", "extreme"):
        r = [x for x in res if x[0] == d]
        g = [x for x in r if x[3] is not None]
        if not g:
            continue
        ratio = [x[3][1:, 1].min() / x[3][0, 1] for x in g]
        print("%-8s families %d of %d, largest amplitude median %.3g max %.3g, smallest q %.3g, smallest q(A)/q_Hopf %.3f, sign changes %d"
              % (d, len(g), len(r), np.median([x[3][-1, 0] for x in g]), max(x[3][-1, 0] for x in g),
                 min(x[3][:, 1].min() for x in g), min(ratio), sum((x[3][:, 1] <= 0).any() for x in g)), flush=True)
        i = int(np.argmin(ratio))
        print("   weakest:", g[i][1], g[i][2], [a.round(4).tolist() for a in g[i][4]], "\n   A, q, T:", g[i][3].round(5).tolist())
        i = int(np.argmin([x[3][:, 1].min() for x in g]))
        W, gamma, delta = g[i][4]
        print("   smallest q %.3g = %.3g * min(delta/gamma):" % (g[i][3][:, 1].min(), g[i][3][:, 1].min() / (delta / gamma).min()),
              [["%.4g" % v for v in np.ravel(a)] for a in g[i][4]])
        print("   smallest q / min(delta/gamma) over all families: %.3g" % min(x[3][:, 1].min() / (x[4][2] / x[4][1]).min() for x in g))


if __name__ == "__main__":
    dict(control=control, sweep=sweep)[sys.argv[1]]()

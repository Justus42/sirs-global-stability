"""Numerical hints only (floating point), no proofs.

ring   : SEIRS with L equal latent stages, one infectious stage, one immune stage; ring of N identical cities, city i is
         infected by city i+1 only.  Largest real part of the eigenvalues, one city against ring.
const  : chain of K equal stages with constant infectivity, one city and ring.
late   : K = 1 + m stages, first one infectious, share q of all transmission comes from the m late stages.
open   : SAIRS with kappa > gamma and delta*kappa >= gamma*(alpha+kappa) (case left open): simulated networks.
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp


def jac(beta, r, d, R0, phase=1.0):
    """linearisation of one Fourier mode of the ring (phase = exp(2 pi i k/N)); phase 1 = one city."""
    r = np.asarray(r, float)
    n = len(r)
    beta = np.asarray(beta, float) / (np.asarray(beta) / r).sum() * R0
    x = 1 / R0
    f = (1 - x) / ((1 / r).sum() + 1 / d) / x
    M = np.zeros((n + 1, n + 1), complex)
    M[0, :n] += x * beta * phase
    M[0] -= f
    for k in range(n):
        M[k, k] -= r[k]
        M[k + 1, k] += r[k]
    M[n, n] -= d
    return M


def growth(beta, r, d, R0, N=1):
    return max(np.linalg.eigvals(jac(beta, r, d, R0, np.exp(2j * np.pi * k / N))).real.max() for k in range(N // 2 + 1))


def best(make, N, ds, Rs):
    return "growth %.5f at delta=%.3g, R0=%.3g" % max((growth(*make(), d, R, N), d, R) for d in ds for R in Rs)


def newton(L, rI, d, R0, k, N):
    """the ring eigenvalue at 40 digits, from 1 + f S(z) = a(z) e^{i phi} and not from the matrix (long chains are
    ill conditioned): a = (L stages of rate 1, then rI), S = share still not susceptible, transformed."""
    import mpmath as mp
    mp.mp.dps = 40
    d, R0, rI = mp.mpf(d), mp.mpf(R0), mp.mpf(rI)
    f = (R0 - 1) / (L + 1 / rI + 1 / d)
    a = lambda z: (1 + z) ** (-L) * rI / (rI + z)
    S = lambda z: (1 - a(z)) / z + a(z) / (z + d)
    ph = mp.expjpi(mp.mpf(2) * k / N)
    F = lambda z: 1 + f * S(z) - a(z) * ph
    ev = np.linalg.eigvals(jac(np.eye(L + 1)[-1], np.r_[np.ones(L), float(rI)], float(d), float(R0), complex(ph)))
    z = mp.findroot(F, mp.mpmathify(complex(ev[ev.real.argmax()])))
    return z, abs(F(z))


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "ring":
        for L in (2, 10, 20, 40, 60):
            r = np.ones(L + 1)
            r[-1] = 5.0
            mk = lambda: (np.eye(L + 1)[-1], r)
            ds, Rs = np.geomspace(.02, 5, 9), 1 + np.geomspace(.1, 100, 9)
            print(f"L={L:3d} latent stages of mean 1, infectious mean 0.2: max growth one city {best(mk, 1, ds, Rs)}, ring of 12 {best(mk, 12, ds, Rs)}", flush=True)
        for L, d, R0 in ((20, .631, 4.162), (40, .631, 4.162), (60, .316, 4.162)):
            z, k = max(((newton(L, 5, d, R0, k, 12)[0], k) for k in range(7)), key=lambda t: t[0].real)
            print(f"  40 digits, L={L}, delta={d}, R0={R0}: eigenvalue {complex(z):.6f}, wave number {k} of 12, residual {float(newton(L, 5, d, R0, k, 12)[1]):.0e}")
    if mode == "const":
        for K in (2, 4, 10, 30):
            mk = lambda: (np.ones(K), np.ones(K))
            ds, Rs = np.geomspace(.01, 100, 13), 1 + np.geomspace(.01, 1000, 13)
            print(f"K={K:3d} constant infectivity: max growth one city {best(mk, 1, ds, Rs)}, ring of 12 {best(mk, 12, ds, Rs)}", flush=True)
    if mode == "late":
        for m in (2, 3, 5, 10, 20):
            qs = [0, .001, .003, .01, .03, .1, .2, .3, .5]
            res = []
            for q in qs:
                g = max(growth(np.r_[(1 - q) * r1, np.full(m, q / m)], np.r_[r1, np.ones(m)], d, R)
                        for r1 in (1, 3, 10, 30, 300) for d in np.geomspace(.1, 10, 9) for R in 1 + np.geomspace(.01, 30, 22))
                res.append((q, bool(g > 1e-6)))
            print(f"m={m:2d} late stages: unstable parameters found for late share q in", [q for q, t in res if t], flush=True)
    if mode == "open":
        rng = np.random.default_rng(int(sys.argv[2]))
        T, worst, done = int(sys.argv[3]), 0, 0
        for _ in range(T):
            n = rng.integers(1, 5)
            ga = np.exp(rng.normal(size=n) * .7)
            ka = ga * (1 + np.exp(rng.normal(size=n)))
            al = np.exp(rng.normal(size=n) * .7)
            de = ga * (al + ka) / ka * (1 + np.exp(rng.normal(size=n)))
            WA, WI = [np.exp(rng.normal(size=(n, n))) * (rng.random((n, n)) < .6) for _ in range(2)]
            for i in range(n):
                WA[i, (i + 1) % n] += .3
                WI[(i + 1) % n, i] += .1
            K = WA / (al + ka) + WI * al / ((al + ka) * ga)
            s = (1 + np.exp(rng.normal() * 1.5)) / abs(np.linalg.eigvals(K)).max()
            WA, WI = WA * s, WI * s

            def rhs(t, w):
                a, y, z = w.reshape(3, n)
                J = (1 - a - y - z) * (WA @ a + WI @ y)
                return np.r_[J - (al + ka) * a, al * a - ga * y, ka * a + ga * y - de * z]
            w0 = rng.dirichlet(np.ones(4), size=n)[:, :3].T.ravel()
            sol = solve_ivp(rhs, (0, 400), w0, method="LSODA", rtol=1e-9, atol=1e-12)
            res = abs(rhs(0, sol.y[:, -1])).max()
            alive = sol.y[:n, -1].min() > 1e-6
            done += alive and res < 1e-7
            worst = max(worst, res)
        print(f"SAIRS open case: {done} of {T} networks at rest in an endemic state at t=400, largest remaining speed {worst:.1e}")

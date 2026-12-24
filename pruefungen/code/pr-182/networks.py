"""PR 182, ten-city tables recomputed with own equations (only the recipe for sizes and random seed is taken from the checked network.py)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
Y = 365.25


def region(eps, R, d, im, sp, n=10):
    g = np.random.default_rng(3)
    N = np.exp(g.normal(0, 1, n)); N /= N.sum()
    k = np.exp(g.normal(0, sp, n)); k /= (k * N).sum()
    a = k * N
    W = ((1 - eps) * np.diag(a) + eps * np.outer(a, a)) / N[:, None]
    return W * R / d / abs(np.linalg.eigvals(W)).max(), np.full(n, 1 / d), np.exp(g.normal(0, sp, n)) / im, N


def study(W, ga, de, nu, N, seed, T=25 * Y):
    n = len(N)
    f = lambda t, u: np.r_[(1 - np.exp(u[:n]) - u[n:]) * (W @ np.exp(u[:n])) * np.exp(-u[:n]) - ga,
                           ga * np.exp(u[:n]) + nu * (1 - np.exp(u[:n]) - u[n:]) - de * u[n:]]
    y0 = np.full(n, 1e-14); y0[seed] = 1e-6 / N[seed]
    s = solve_ivp(f, (0, T), np.r_[np.log(y0), np.zeros(n)], "LSODA", rtol=1e-9, atol=1e-11, t_eval=np.arange(0, T, .5))
    e = solve_ivp(f, (0, 300 * Y), s.y[:, -1], "LSODA", rtol=1e-11, atol=1e-13).y[:, -1]        # equilibrium by running on
    y, z = np.exp(e[:n]), e[n:]
    x = 1 - y - z
    F = W @ y
    D = np.diag
    J = np.block([[x[:, None] * W - D(ga + F), -D(F)], [D(ga - nu), -D(de + nu)]])
    half = -np.log(2) / np.linalg.eigvals(J).real.max()
    I = np.exp(s.y[:n]); tot = N @ I; q = N @ y
    late = lambda v, r: s.t[np.where(abs(v / r - 1) > .2)[0][-1]] / Y
    k = np.where((tot[1:-1] > tot[:-2]) & (tot[1:-1] >= tot[2:]))[0] + 1
    first = [s.t[np.argmax(c > .5 * c[s.t < 1.5 * Y].max())] for c in I]
    return half, max(first) - min(first), tot[k][:5] * 100, late(tot, q), max(late(c, v) for c, v in zip(I, y)), 100 * q, 100 * Y * N @ (nu * x)


if __name__ == "__main__":
    for sp in (0, .3):
        for eps in (1e-6, .01, .1):
            W, ga, de, N = region(eps, 3, 7, Y, sp)
            for nm, seed in (("largest", N.argmax()), ("smallest", N.argmin())):
                h, lag, p, a, b, q, _ = study(W, ga, de, 0 * ga, N, seed)
                print("spread %.1f eps=%.0e first case in %-8s city (%4.1f %% of people): half %4.0f lag %4.0f  rest %.1f / %.1f  equil %.2f  peaks of total %s%s"
                      % (sp, eps, nm, 100 * N[seed], h, lag, a, b, q, " ".join("%.2f" % v for v in p), "  LATER PEAK HIGHER" if (np.diff(p) > 1e-3).any() else ""))
    print("== equal doses, all or half of the people")
    N = np.full(10, .1); o = np.ones(10); h5 = np.r_[np.ones(5), np.zeros(5)]
    def doses(W, nu):                      # equilibrium of the two groups by fixed point
        f = W @ o
        for _ in range(4000):
            x = 1 / (1 + nu * Y + f * (7 + Y)); f = W @ (x * f * 7)
        return 100 * Y * (N * nu * x).sum()
    for eps in (.01, .1):
        W = ((1 - eps) * np.eye(10) + eps / 10) * 3 / 7
        nu = .4 * 2 / Y
        D = doses(W, nu * o)
        nh = brentq(lambda v: doses(W, v * h5) - D, nu, 40 * nu, xtol=1e-9)
        for nm, v in (("all", nu * o), ("half", nh * h5)):
            r = study(W, o / 7, o / Y, v, N, 0)
            print("eps=%.2f %-4s doses %.1f half %.0f equil %.3f rest %.1f / %.1f" % (eps, nm, r[6], r[0], r[5], r[3], r[4]))

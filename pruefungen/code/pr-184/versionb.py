"""PR 184, model B (births b N, infection by shares), one city: example below the threshold and the carriers, own equations (absolute numbers, not shares)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def shares(c, F):
    """growing solution of the linear system for given force of infection F"""
    A = np.array([[c["b"] - c["mu"] - c["nu"] - F, c["b"], c["b"], c["b"] + c["dl"]], [F, -(c["al"] + c["ka"] + c["mu"] + c["da"]), 0, 0],
                  [0, c["al"], -(c["ga"] + c["mu"] + c["dy"]), 0], [c["nu"], c["ka"], c["ga"], -(c["dl"] + c["mu"])]])
    w, V = np.linalg.eig(A)
    k = w.real.argmax()
    u = V[:, k].real
    return u / u.sum(), w[k].real


def threshold(c, F, s):
    """R such that F is an equilibrium; s = part of infections from the second stage at small prevalence"""
    u, g = shares(c, F)
    r, rho, e = c["al"] + c["ka"] + c["b"] + c["da"], c["ga"] + c["b"] + c["dy"], c["dl"] + c["b"]
    x0 = e / (e + c["nu"])
    return F / (((1 - s) * r * u[1] + s * r * rho / c["al"] * u[2]) / x0), u, g


def turning(c, s):
    F = np.exp(np.linspace(-12, 8, 1500))
    R = np.array([threshold(c, f, s)[0] for f in F])
    return R.min(), F[R.argmin()], R


if __name__ == "__main__":
    c = dict(b=.05, mu=.02, nu=0., dl=20., al=.2, ka=0., ga=.05, da=20., dy=0.)
    Rm, Fm, _ = turning(c, 1.)
    print("smallest threshold number with infection %.4f at F=%.3f" % (Rm, Fm))
    lo = brentq(lambda l: threshold(c, np.exp(l), 1.)[0] - .52, -12, np.log(Fm))
    hi = brentq(lambda l: threshold(c, np.exp(l), 1.)[0] - .52, np.log(Fm), 8)
    for l in (lo, hi):
        _, u, g = threshold(c, np.exp(l), 1.)
        print("R=0.52 equilibrium shares", np.round(u, 5), "population growth rate %.4f" % g)
    r, rho = c["al"] + c["ka"] + c["b"] + c["da"], c["ga"] + c["b"] + c["dy"]
    be = .52 * r * rho / c["al"]
    def f(t, u):
        x, a, y, z = u; N = u.sum(); J = be * x * y / N
        return [c["b"] * N - c["mu"] * x + c["dl"] * z - J, J - (c["al"] + c["ka"] + c["mu"] + c["da"]) * a, c["al"] * a - (c["ga"] + c["mu"]) * y, c["ga"] * y + c["ka"] * a - (c["dl"] + c["mu"]) * z]
    for y0 in (1e-4, 3e-3, 8e-3, 2e-2, .1):
        s = solve_ivp(f, (0, 200), [1 - y0, 0, y0, 0], "Radau", rtol=1e-9, atol=1e-14)
        u = s.y[:, -1]
        print("start with %.2f %% in the second stage: after 200 years shares a %.2g y %.2g, population %.3g times" % (100 * y0, u[1] / u.sum(), u[2] / u.sum(), u.sum()))
    print("== carriers for life after an acute illness of 4 weeks (birth = death rate 0.03)")
    for dth, yrs, s in ((.15, 1, 1.), (.15, 1, .3), (.15, 10, 1.), (.01, 1, 1.)):
        for nu in (0., .1):
            c = dict(b=.03, mu=.03, nu=nu, dl=1 / yrs, al=.03 * 13, ka=(1 - dth - .03) * 13, ga=0., da=dth * 13, dy=0.)
            print("deaths %2.0f %%, immunity %2d y, infections by carriers %3.0f %%, vaccination rate %.1f: smallest threshold number %.4f" % (100 * dth, yrs, 100 * s, nu, turning(c, s)[0]))

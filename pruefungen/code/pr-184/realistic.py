"""PR 184, section 7 recomputed with own matrices: model I, one city, R0 = 3, vaccination 0.1 per year, life expectancy 70 years, both stages equally infectious.
All modes, not only the swinging one.  Also the time after an outbreak (1 infected per million) until infected / population stay within 5 % of the equilibrium."""
import numpy as np
from scipy.integrate import solve_ivp
from response_search import resp
MU, NU, DL = 1 / 70, .1, 1.


def city(first, ill, second, imm, d1, d2):
    r, h = 365 / first, 365 / second
    return dict(al=(1 - d1) * ill * r, ka=(1 - d1) * (1 - ill) * r, ga=(1 - d2) * h, da=d1 * r, dy=d2 * h, dl=1 / imm)


def study(c, R0, nu=NU):
    r, rho, e = c["al"] + c["ka"] + c["da"] + MU, c["ga"] + c["dy"] + MU, c["dl"] + MU
    X = 1 / (MU + nu - c["dl"] * nu / e)
    be = R0 / X / (1 / r + c["al"] / (r * rho))
    x = X / R0
    q = c["al"] / rho; zq = (c["ka"] + c["ga"] * q) / e
    # x balance: 1 = (mu+nu) x - dl (zq a + nu x/e) + r a
    a = (1 - (MU + nu) * x + c["dl"] * nu * x / e) / (r - c["dl"] * zq)
    y, z = q * a, zq * a + nu * x / e
    F = be * (a + y)
    J = np.array([[-MU - nu - F, -be * x, -be * x, c["dl"]], [F, be * x - r, be * x, 0], [0, c["al"], -rho, 0], [nu, c["ka"], c["ga"], -e]])
    v = np.linalg.eigvals(J)
    o = v[abs(v.imag) > 1e-9]
    k = o[o.real.argmax()] if len(o) else None
    w = max(max(resp(MU, nu, c["dl"], c["al"], c["ka"], c["ga"], c["da"], c["dy"], F)), 0)
    f = lambda t, u: [1 - (MU + nu) * u[0] + c["dl"] * u[3] - be * u[0] * (u[1] + u[2]), be * u[0] * (u[1] + u[2]) - r * u[1], c["al"] * u[1] - rho * u[2], c["ka"] * u[1] + c["ga"] * u[2] + nu * u[0] - e * u[3]]
    N0 = 1 / MU
    t = np.linspace(0, 400, 400001)
    s = solve_ivp(f, (0, 400), [X, 1e-6 * N0, 0, N0 - X], "Radau", rtol=1e-8, atol=1e-12 * N0, t_eval=t).y
    late = lambda q, qs: t[max(np.where(np.r_[True, abs(q / qs - 1) > .05])[0][-1] - 1, 0)]
    return (x + a + y + z) * MU, (2 * np.pi / abs(k.imag), -1 / k.real) if k is not None else (np.inf, np.nan), -1 / v.real.max(), w, late(s[1] + s[2], a + y), late(s.sum(0), x + a + y + z), 100 * (a + y) / (x + a + y + z)


for nm, c in (("COVID-19 0.31 %", city(5, .6, 7, 1, 0, .00314 / .6)), ("COVID-19 age 90", city(5, .6, 7, 1, 0, .203 / .6)), ("cholera treated", city(3, .25, 7, 1, 0, .01)),
              ("cholera untreated", city(3, .25, 7, 1, 0, .5)), ("typhoid-like", city(28, .03, 3650, 2, .0249, 0))):
    off = dict(c, ka=c["ka"] + c["da"], ga=c["ga"] + c["dy"], da=0., dy=0.)
    for R0 in (1.5, 3, 10):
        A, B = study(c, R0), study(off, R0)
        print("%-18s R0=%4.1f population %5.1f %% waves %.2f (%.2f) y, swing damped in %.2f (%.2f) y, SLOWEST mode %.1f (%.1f) y; response in C %.4f; after an outbreak infected within 5 %% for good after %.0f (%.0f) y, population after %.0f y; infected %.1f %%"
              % (nm, R0, 100 * A[0], A[1][0], B[1][0], A[1][1], B[1][1], A[2], B[2], A[3], A[4], B[4], A[5], A[6]))

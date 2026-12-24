"""PR 182, section 5: 'in the 20 network runs no later peak of the total was higher'.  Unequal cities, eps=1e-6, first case in the largest city
(the author's own run).  Peaks of the total without the author's cut-off at 1.2 x equilibrium, two solvers and time grids."""
import numpy as np
from scipy.integrate import solve_ivp
from networks import region, Y
for R, d, im in ((3, 7, Y), (8.2, 7, .75 * Y)):
    for eps in (1e-6, 1e-4, .01, .1, 1.):
        W, ga, de, N = region(eps, R, d, im, .3)
        n = 10
        f = lambda t, u: np.r_[(1 - np.exp(u[:n]) - u[n:]) * (W @ np.exp(u[:n])) * np.exp(-u[:n]) - ga, ga * np.exp(u[:n]) - de * u[n:]]
        y0 = np.full(n, 1e-14); y0[N.argmax()] = 1e-6 / N.max()
        for meth, tol, dt in (("LSODA", 1e-10, .5), ("DOP853", 1e-9, .3)):
            t = np.arange(0, 8 * Y, dt)
            s = solve_ivp(f, (0, 8 * Y), np.r_[np.log(y0), np.zeros(n)], meth, rtol=tol, atol=1e-12, t_eval=t)
            tot = 100 * N @ np.exp(s.y[:n])
            k = np.where((tot[1:-1] > tot[:-2]) & (tot[1:-1] >= tot[2:]))[0] + 1
            print("R0=%.1f eps=%.0e %-6s peaks %% %s (days %s)%s" % (R, eps, meth, " ".join("%.3f" % v for v in tot[k][:8]), " ".join("%.0f" % v for v in t[k][:8]), "  RISES" if (np.diff(tot[k][:8]) > 1e-3).any() else ""))

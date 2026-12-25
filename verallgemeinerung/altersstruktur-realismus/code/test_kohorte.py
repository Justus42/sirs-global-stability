"""Positive control: independent ODE integration, finite differences, and the
five-stage example from the assignment (unproved hint)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from kohorte import cohort, phi, refine

Ls = [2, .3, .3, 1, 3]
b = [1, .001, .001, .01, .001]; g = [1, .001, 30, .5, .5]
w = [.001, 30, .001, .001, .001]; h = [1e-5, 1e-5, 1e-5, 1, 1e-5]
da, (B, G, W, H) = refine(Ls, (b, g, w, h), 2000)
mid = np.cumsum(da) - da / 2
l = np.exp(-.01 * mid)
V, muv, kap = 2000., 20., 3.1134
# 1) against solve_ivp
for J in (.5, 5., 50.):
    x = np.array([1., 0.])
    for L, bb, gg, ww in zip(Ls, b, g, w):
        x = solve_ivp(lambda t, y: [-J*bb*y[0] + ww*(1-y[0]-y[1]), J*bb*y[0]-gg*y[1]],
                      (0, L), x, method='Radau', rtol=1e-11, atol=1e-14).y[:, -1]
    e = cohort(J, da, B, G, W)[0][-1, :2]
    print('ODE vs expm', J, np.abs(x - e).max()); assert np.abs(x - e).max() < 1e-8
    d = 1e-4*J
    fd = J*(phi(J+d, da, B, G, W, H, l)[0]-phi(J-d, da, B, G, W, H, l)[0])/(2*d)
    print('  J Phi\' fd vs exact', fd, phi(J, da, B, G, W, H, l)[1])
    assert abs(fd - phi(J, da, B, G, W, H, l)[1]) < 1e-6
# 2) example: roots
f = lambda J: kap*(V-J)*phi(J, da, B, G, W, H, l)[0] - muv
Js = np.geomspace(.01, 1000, 200); F = [f(J) for J in Js]
roots = [brentq(f, Js[k], Js[k+1]) for k in range(199) if F[k]*F[k+1] < 0]
print('equilibria', roots, 'R0^2-type number', kap*V/muv*phi(1e-7, da, B, G, W, H, l)[0])

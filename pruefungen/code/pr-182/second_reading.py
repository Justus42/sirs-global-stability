"""PR 182, new head ac45898: numbers that are new in the text, with own code."""
import numpy as np
from one_city import model, run, Y
R, im = 8.2, 3.2 * Y
_, old, _ = model(R, 7, im)
for fac in (.5, 1, 5):
    par, eq, e = model(R, 7, im, .5 * 7.2 / (im * fac), im * fac)
    s, P, L = run(par, [old[0], np.log(old[1]), old[2], 0.], 60 * Y)
    print("vaccination q=.5 from the resting equilibrium, protection x%.1f: y/y* after 10 years %.3f, y* / old y* %.3f" % (fac, np.exp(s.sol(10 * Y)[1]) / eq[1], eq[1] / old[1]))
from scipy.integrate import solve_ivp
a, im = 1 / 3.5, Y
j = (1 - 1 / 3) / im / (1 + 7 / im); tot = 7 * j
f = lambda t, u: [(1 - u.sum()) / im - 3 * a * u[0] * u[2], 3 * a * u[0] * u[2] - a * u[1], a * u[1] - a * u[2]]
s = solve_ivp(f, (0, 500), [1.001 / 3, 0, tot], "DOP853", rtol=1e-11, atol=1e-14, dense_output=True)
t = np.linspace(0, 500, 500001); x, E, I = s.sol(t)
k = np.where((x[:-1] > 1 / 3) & (x[1:] <= 1 / 3))[0]
print("two stages, all infected in stage two at I = I*, x = 1.001/R0: peaks / equilibrium", np.round((E + I)[k] / tot, 4), "days", np.round(t[k], 1))

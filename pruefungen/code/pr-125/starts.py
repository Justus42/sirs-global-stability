"""The five examples of the pull request, and the starts that the definition `infected` decides about
(floating point, implicit solver). First column: distance to the equilibrium with infection at the end."""
import numpy as np
from scipy.integrate import solve_ivp


def run(p, s, T=4000.):
    bA, bI, al, dA, dI, gam, nu, mu = p
    r, g = al + dA + mu, dI + mu

    def f(t, z):
        S, A, I, R = z
        inf = (bA * A + bI * I) * S
        return [mu - inf - (mu + nu) * S + gam * R, inf - r * A, al * A - g * I, dA * A + dI * I + nu * S - (gam + mu) * R]

    z = solve_ivp(f, (0, T), s, method="Radau", rtol=1e-9, atol=1e-13).y
    h = bA + bI * al / g
    S = r / h
    A = ((gam + mu) - (gam + mu + nu) * S) / (gam * (1 + al / g) + r)
    free = np.array([(gam + mu) / (gam + mu + nu), 0, 0, nu / (gam + mu + nu)])
    e = np.array([S, A, al / g * A, 1 - S - A - al / g * A])
    return abs(z[:, -1] - e).max(), abs(z[:, -1] - free).max(), z.min(), abs(z.sum(0) - 1).max()


ex = {"fastVaccination": (4, 4, 1, 1, 1, 1, 1, 0), "slowVaccination": (10, 10, 1, 2, 1, .1, .1, .02),
      "quickFast": (4, 4, 1, 0, 2, 1, 1, 0), "quickSlow": (4, 4, 1, 0, 2, 1, 0, .02),
      "lifelong": (4, 4, 1, .5, 2, 0, .01, .02)}
starts = [(0, 1, 0, 0), (0, 0, 1, 0), (1 - 1e-6, 0, 1e-6, 0), (0, 1e-6, 0, 1 - 1e-6), (.25, .25, .25, .25)]
for n, p in ex.items():
    o = np.array([run(p, s) for s in starts])
    print(f"{n}: farthest from endemic {o[:, 0].max():.1e}, smallest fraction {o[:, 2].min():.1e}, sum off by {o[:, 3].max():.1e}")
q = (4, 0, 1, 1, 1, 1, .2, .1)
print("bI = 0, only second stage at the start: endemic %.2g, disease-free %.2g" % run(q, (.5, 0, .5, 0))[:2])
print("bI = 0, first stage at the start:       endemic %.2g, disease-free %.2g" % run(q, (.5, 1e-6, .5, 0))[:2])
q = (0, 9, 1, 1, 1, 1, .2, .1)
print("bA = 0, only first stage at the start:  endemic %.2g, disease-free %.2g" % run(q, (.5, .5, 0, 0))[:2])
print("no infection at the start:              endemic %.2g, disease-free %.2g" % run(q, (.5, 0, 0, .5))[:2])
q = (3, 3, 1, 0, 0, .5, 0, .2)
print("nobody becomes immune (R* = 0):         endemic %.2g, disease-free %.2g" % run(q, (.3, .1, .1, .5))[:2])

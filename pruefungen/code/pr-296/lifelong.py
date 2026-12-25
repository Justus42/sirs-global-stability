"""The addition on lifelong immunity (delta = 0 in some cities): do the other cities behave "as if those cities were deleted"?
D: R0 = 3, delta = 0, everybody susceptible. K: own R0 = 0.5, delta = 0.1, infected only by D. Without D, K has the one stable equilibrium y = 0."""
import numpy as np
from sirs import run
g = np.ones(2); d = np.array([0., .1])
for name, w, zD in (("D susceptible", 1., 0.), ("control: D deleted", 0., 0.), ("control: 80% of D immune", 1., .8)):
    print(name)
    for eta in (1e-2, 1e-4, 1e-6, 1e-8):
        W = np.array([[3., 0.], [w, .5]]); S = run(W, g, d, np.array([eta, eta]), np.array([zD, 0.]), np.linspace(5, 400, 1500))
        print(f"  infected at the start {eta:.0e}: largest y in K {max(s[0][1] for s in S):.1e}, at the end {S[-1][0][1]:.0e}")

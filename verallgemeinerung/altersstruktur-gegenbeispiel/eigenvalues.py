"""Linear stability of the equilibria by counting zeros of W(z)-1 with Re z > 0 (floating point, no proof).

W(z) = K(z) int h y da, where y is the response of the infected to a force perturbation exp(z t).
Counted by the winding of W(iy)-1, y in [0,200]; a count of 0 means: small disturbances die out.
Usage: eigenvalues.py simple|mosq J [J ...]
"""
import sys
import numpy as np
from scipy.linalg import expm

MODELS = {   # phases (length, b, g, w, h), mu, linear decline of the weight?
    "simple": ([(20, 1, 10, 0, 0), (1, 2000, 0, 0, 0), (1, 1, 0, 10, 0), (2, 1, 10, 0, 0), (3, 1, 10, 0, 200 / 3)], 0),
    "mosq": ([(2, 1, 1, .001, 1e-5), (.3, .001, .001, 30, 1e-5), (.3, .001, 30, .001, 1e-5),
              (1, .01, .5, .001, 1), (3, .001, .5, .001, 1e-5)], .01)}
model = sys.argv[1]
PH, mu = MODELS[model]


def W(J, z):
    n = len(z)
    v = np.zeros((n, 8), complex)
    v[:, 0] = 1
    for L, b, g, w, h in PH:
        A = np.array([[-J*b - mu, 0, w], [J*b, -g - mu, 0], [0, g, -w - mu]], float)
        M = np.zeros((n, 8, 8), complex)
        M[:, :3, :3] = M[:, 3:6, 3:6] = A
        for k in range(3):
            M[:, 3+k, 3+k] -= z
        M[:, 3, 0], M[:, 4, 0] = -b, b
        M[:, 6, 4] = h
        M[:, 7, 6] = 1/3 if h else 0
        v = np.einsum("nij,nj->ni", expm(M*L), v)
    if model == "simple":
        return v[:, 7]
    lam = 20*J/(2000 - J)
    return v[:, 6]*3.1134*(2000 - J)/(z + lam + 20)


for J in map(float, sys.argv[2:]):
    y = np.concatenate([np.linspace(0, 20, 6001), np.linspace(20, 200, 6000)[1:]])
    f = W(J, 1j*y) - 1
    d = np.angle(f[1:]/f[:-1])
    print(f"J = {J}: zeros with Re z > 0: {-d.sum()/np.pi:.2f} (largest angle step {abs(d).max():.2f}, |W| for y > 50 at most {abs(f[y > 50] + 1).max():.2f})", flush=True)

"""Constant b, g, w in a city, only the infectivity depends on age: how negative can d ln i / d ln J get?  (floating point)

Exact solution of the 3-state chain by eigenvalues; the derivative in J by central differences.  g = 1, ages up to 60/w.
Printed: min over age and J of  (J/i) di/dJ.  Below -1 a network can have several equilibria (BEWEIS.md, section 6)."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar


def log_i(J, w, a):
    # i'' + (J + 1 + w) i' + (J + w + J w) i = J w,  i(0) = 0, i'(0) = J
    B, C = J + 1 + w, J + w + J * w
    d = np.sqrt(B * B - 4 * C + 0j)
    p, q = (-B + d) / 2, (-B - d) / 2
    ie = J * w / C
    u = (J + ie * q) / (p - q)
    return ie + u * np.exp(p * a) - (ie + u) * np.exp(q * a)


def lowest(J, w):
    a = np.concatenate([np.linspace(0.01, 60, 6000), np.geomspace(60, 60 / w, 3000)])
    h = 1e-5 * J                                  
    i = log_i(J, w, a).real
    k = np.argmin(J * (log_i(J + h, w, a).real - log_i(J - h, w, a).real) / (2 * h) / i)
    return J * (log_i(J + h, w, a[k]).real - log_i(J - h, w, a[k]).real) / (2 * h) / i[k], a[k]


def worst(ratio):
    Js = np.geomspace(0.02, 50, 160) * 1.0001
    v = [lowest(J, 1 / ratio)[0] for J in Js]
    J = Js[int(np.argmin(v))]
    r = minimize_scalar(lambda x: lowest(np.exp(x), 1 / ratio)[0], bounds=(np.log(J / 1.1), np.log(J * 1.1)), method="bounded")
    return r.fun, np.exp(r.x), lowest(np.exp(r.x), 1 / ratio)[1]


for ratio in (2, 10, 40, 60, 200, 1000, 10000):
    v, J, a = worst(ratio)
    print(f"g/w = {ratio:6g}:  min = {v:8.4f}  at J = {J:.3f} g = {J * ratio:.1f} w,  age {a:.2f}/g")
c = brentq(lambda r: worst(r)[0] + 1, 45, 65, xtol=1e-3)
print(f"-1 is reached at g/w = {c:.2f}, J = {worst(c)[1]:.3f} g")
v = [(lowest(J, 1e-4)[0], J * 1e4) for J in np.geomspace(5e-4, 1e-2, 200)]
print("g/w = 10000: smallest J with min < -1:", f"{min(J for m, J in v if m < -1):.1f} w")

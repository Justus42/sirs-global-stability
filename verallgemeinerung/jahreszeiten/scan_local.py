"""eps at which the yearly rhythm, followed from eps = 0, loses local stability."""
import numpy as np
from model import *


def local(R, g, d, nu=0.0, mu=0.0, step=0.01):
    y, z = equilibrium(R, g, d, nu, mu)
    u, e = np.log(y), 0.0
    while e < 1 - 1e-9:
        e = min(1.0, e + step)
        ok, u, z, m, tr, de = newton(u, z, R, g, d, e, nu, mu, steps(R, g, e))
        if not ok:
            return np.nan
        if m >= 1:
            return e
    return np.inf

"""Float check: the form of Delta used for the bounds in roots.py equals the form that is evaluated there (example B)."""
import numpy as np
from flint import acb
from roots import B
ex = B(); F = float(ex.F.mid()); c = float(ex.c.mid())
gx, gw = np.polynomial.legendre.leggauss(60)
x = 4 * (gx + 1); w = 4 * gw
Gam = lambda x: np.where(x < 8, (x / 8)**3 * (10 - 15 * (x / 8) + 6 * (x / 8)**2), 1.)
IG = lambda x: np.where(x < 8, 8 * (x / 8)**4 * (2.5 - 3 * (x / 8) + (x / 8)**2), x - 4.)
G0 = lambda x: np.exp(-F * IG(x))
gh, wh = np.polynomial.laguerre.laggauss(80)
def q(v):
    # u in [0, 8-v] : Gamma(u+v) < 1 only there
    L = 8 - v; u = L * (gx + 1) / 2
    return (L / 2 * gw * Gam(u) * (1 - Gam(u + v)) * G0(u + v)).sum()
def delta2(z):
    f = np.exp(-10 * z) / (1 + z)
    a = (1 - f) / z + f * (w * (1 - Gam(x)) * G0(x) * np.exp(-z * x)).sum()
    qq = sum(wi * q(vi) * np.exp(-z * vi) for vi, wi in zip(x, w))
    s = z + 1; lam = c * ((1 - np.exp(-10 * s)) / s + np.exp(-10 * s) / (s + 1))
    return 1 + F * a - lam / 2 * (1 + F * F * qq)
for z in (0.3 + 0.7j, 1.5j, 0.02746 + 0.30074j, 2 - 2j):
    d = ex.D(acb(z)); d = complex(float(d.real.mid()), float(d.imag.mid()))
    print("z = %s   |difference| = %.1e" % (z, abs(d - delta2(z))))

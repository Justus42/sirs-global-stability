"""Statement A of SATZ.md: shape of protection and schedule fixed, protection time T / infectious period D_I grows.
Columns: number of growing modes, true fast mode (Re z) * T, predicted -(F+m+w0)/2 * T, own period / T.
Last block: exactly fixed interval for contrast (theorem 3 of ../auffrischung/SATZ.md), approximated by cv = 0.002."""
import numpy as np
from scipy.optimize import brentq
from multiprocessing import Pool
from schedule import City
RATIO = (26, 52, 104, 260, 1040, 4160, 16640)
# (R0, cx, cv of the interval); the interval M is chosen so that without infection the susceptible share is
# 1/R0 + 0.4 (1 - 1/R0), a value between "infection just dies out" and "no protection at all"
CASES = [(2, 1, .1), (2, 1, .05), (2, .5, .1), (2, .35, .1), (1.5, .25, 1), (3, .5, .1), (3, 1, .2), (5, .7, .1),
         (2, 1, .002)]


def job(a):
    (R0, cx, cv), r = a
    T = 7. * r
    amax = 12 * T if cv < .6 else 40 * T
    c = City(R0, T, cx, h=T / 2500 if cv < .6 else T / 1000, amax=amax, shape=cv)
    M = brentq(lambda M: c.dfe(M) - 1 / R0 - .4 * (1 - 1 / R0), .05 * T, 20 * T)
    e = c.equilibrium(M)
    if e is None:
        return None
    nz = round(c.stability(e, pad=2 ** 18, want_root=False)[0])
    om, g, _ = c.short_limit(e)
    z = c.near(e, g + 1j * om)
    return M / T, nz, z.real * T, g * T, 2 * np.pi / om / T, z.imag / om


if __name__ == "__main__":
    print(__doc__)
    with Pool(4) as p:
        it = p.imap(job, [(c, r) for c in CASES for r in RATIO])
        for c in CASES:
            print("\nR0=%g cx=%g cv=%g" % c)
            for r in RATIO:
                q = next(it)
                print("  T/D_I=%6d " % r + ("infection dies out" if q is None else
                      "M/T %.2f  growing modes %2d  Re z*T %8.3f  predicted %8.3f  period/T %.4f  Im z/Omega %.3f" % q), flush=True)
    print("\nGradual loss with remainder q (SATZ.md, statement D): fast mode against the formula")
    print("  -(1/2) [ (int s'(s-q) m + s'(0) int s m) / int s (s-q) m + F q ],  s = sigma, m = clock density")
    from gradual import make
    for q, th, ct, cv, FM in ((.3, .9, .5, .5, 1.), (.2, 1., .7, 1., 2.), (0., 1., .5, .4, 1.)):
        for r in (260, 2600, 26000):
            c, e = make(q, th, ct, cv, 7. * r, FM)
            s = 1 - c.P
            m = c.G(e["M"]) * c.Q(e["F"])[0]
            ds = np.gradient(s, c.h)
            A0 = (s * (s - q) * m).sum()
            g = -.5 * (((ds * (s - q) * m).sum() + ds[0] * (s * m).sum()) / A0 + e["F"] * q)
            z = c.near(e, g + 1j * np.sqrt(e["F"] * c.gamma * A0 / (s * m).sum()))
            print("  q=%g theta/M=%g ct=%g cv=%g M/D_I=%6d  Re z*M %8.3f  formula %8.3f" % (q, th, ct, cv, r, z.real * e["M"], g * e["M"]))

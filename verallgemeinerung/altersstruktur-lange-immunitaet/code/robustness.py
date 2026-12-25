"""Floating point: do the unstable examples survive changes?  Leading eigenvalue near the certified one."""
import numpy as np
from steps import EXAMPLES, eigenvalue, char, r0

D = .1


def curves(name, blur=0., survival=False, K=None):
    d, b, H, w, g, J = EXAMPLES[name]
    n = int(round(sum(d) / D))
    a = (np.arange(n) + .5) * D
    k = np.searchsorted(np.cumsum(d), a)
    b, H = np.array(b, float)[k], np.array(H, float)[k]
    if blur:                      # linear ramps of width 2*blur instead of jumps
        m = int(round(blur / D))
        f = lambda x: np.convolve(np.pad(x, m, mode="edge"), np.ones(2 * m + 1) / (2 * m + 1), "valid")
        b, H = f(b), f(H)
    if survival:                  # Gompertz mortality, life expectancy about 75 years
        H = H * np.exp(-5e-5 / .09 * (np.exp(.09 * a) - 1))
    return [D] * n, b, H, w, g, J


def report(label, d, b, H, w, g, J, z):
    n = len(d)
    a = (d, J * b, [g] * n, [w] * n, H)
    z, ok = eigenvalue(z, *a)
    good = ok and abs(char(z, *a)) < 1e-8
    print(f"   {label:34s} z = {z.real:+.4f} {z.imag:+.3f}i  R0 = {r0(*a):.3f}  {'ok' if good else 'NO ROOT FOUND'}")
    return z


Z = {"M10": .06 + 1.64j, "M5": .05 + 2.14j, "M2": .25 + 3.24j}
for name in EXAMPLES:
    print(name)
    z = report("as certified", *curves(name), Z[name])
    report("realistic survival curve", *curves(name, survival=True), z)
    for blur in (.2, .5, .8):
        report(f"jumps blurred over {2 * blur:.1f} years", *curves(name, blur), z)
    y = z
    for days in (10, 14, 21):
        d, b, H, w, g, J = curves(name)
        y = report(f"infection lasts {days} days", d, b, H, w, 365 / days, J, y * (.85 if days > 10 else 1))
    y = z
    for f in (1.5, 2., 3.):
        d, b, H, w, g, J = curves(name)
        y = report(f"pressure J* times {f}", d, b, H, w, g, f * J, y * 1.15)

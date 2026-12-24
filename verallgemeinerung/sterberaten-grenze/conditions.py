"""Exact (fractions): admissible rates, R0 > 1, ratio k and which known conditions the cities M violate. Then k from the roots for net B."""
from fractions import Fraction as Q
import mpmath as mp
from networks import NETS
mp.mp.dps = 40
for name, net in NETS.items():
    prod = Q(1); m = len(net['unit'])
    for i, c in enumerate(net['unit']):
        c = {k: Q(repr(v)) for k, v in c.items()}; assert all(v >= 0 for v in c.values())
        r, e = c['gam']+c['muI'], c['dl']+c['muR']; a = c['muS']+c['nu']
        x0 = c['birth']/(a - c['dl']*c['nu']/e); xs = c['birth']/(a + c['F'] - c['dl']*(c['gam']*c['F']/r + c['nu'])/e)
        # check the equilibrium in all three equations
        y = c['F']*xs/r; z = (c['gam']*y + c['nu']*xs)/e; assert c['birth'] - a*xs - c['F']*xs + c['dl']*z == 0 and min(xs, y, z) > 0
        prod *= x0/xs
        if i == 0:
            f = lambda q: (q + mp.mpf(str(float(a))))*(q + mp.mpf(str(float(e)))) - mp.mpf(str(float(c['dl'])))*mp.mpf(str(float(c['nu'])))
            slow = lambda B, C: 2*C/(B + mp.sqrt(B*B - 4*C))                  # smaller root of q^2 - Bq + C
            M_ = lambda v: mp.mpf(v.numerator)/v.denominator
            D0 = slow(M_(a+e), M_(a*e - c['dl']*c['nu'])); D1 = slow(M_(r+e), M_(r*e - c['gam']*c['dl']))
            A0 = 1 + c['nu']/c['dl']; beta = float(A0/(A0 + c['F']*(1/c['gam'] + 1/c['dl'])))
            print(f"{name}: cities M: loss rate without infection {mp.nstr(D0, 8)}, with immediate reinfection {mp.nstr(D1, 8)}, k = {mp.nstr(D0/D1, 6)}, beta = {beta:.4f}, a = {mp.nstr(D0*beta, 5)}")
            print(f"   immunity lasts 1/{float(c['dl']/c['gam']):.6g} of the infection; in the slow limit (K) and (M) need k <= 1, (Z) needs k <= 1 + del/(del+nu) = {float(1 + c['dl']/(c['dl']+c['nu'])):.4g}")
    print(f"   R0 = {float(prod)**(1/m):.6g}  (R0^{m} exact fraction, > 1: {prod > 1})")

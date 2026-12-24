"""PR 182: vaccination switched on in the resting endemic state (R0=8.2, 7 days, 3.2 years), vaccine protection of other duration.
Swinging mode against ALL modes, and the time until infections stay within 20 % / 5 % of the new equilibrium."""
import numpy as np
from one_city import model, run, rest, Y
im, R = 3.2 * Y, 8.2
_, old, _ = model(R, 7, im)
print("old equilibrium %.3f %% infected" % (100 * old[1]))
for fac in (.5, 1, 2, 5):
    for q in (.25, .5, .75):
        par, eq, e = model(R, 7, im, q * 7.2 / (im * fac), im * fac)
        o = e[abs(e.imag) > 0].real.max()
        r = e[(e.imag == 0)].real.max()
        T = 150 * Y
        s, P, L = run(par, [old[0], np.log(old[1]), old[2], 0.], T)
        pk = P[1][:3]
        print("vaccine x%.1f q=%.2f half-life swinging %4.0f d, slowest of all %5.0f d | within 20 %% after %5.2f y, 5 %% after %5.2f y | trough %.2g per million, later peaks %% %s, equilibrium %.3f"
              % (fac, q, -np.log(2) / o, -np.log(2) / r, rest(s, eq[1], T), rest(s, eq[1], T, .05), 1e6 * L[1].min() if len(L) else np.nan, " ".join("%.3f" % (100 * p) for p in pk), 100 * eq[1]))

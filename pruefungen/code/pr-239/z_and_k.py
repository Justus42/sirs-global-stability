"""Vaccination: (Z) a - tau nu <= 2 q1 against k = D0/D1 <= 2, exact decay rates. In the slow limit (Z) is k <= 1 + del/(del+nu)."""
import numpy as np
def small(a, b, c, d): t = a+d; D = a*d-b*c; return 2*D/(t+np.sqrt(t*t-4*D))
def both(mS, mI, mR, g, d, nu):
    a, r, e = mS+nu, g+mI, d+mR; tau = ((r-e)+np.sqrt((r-e)**2+4*g*d))/(2*g); q1 = small(r, d, g, e); return a-tau*nu, q1, small(a, d, nu, e)/q1
A, q1, k = both(1., 1., 2., 1e4, 1e4, 1e6); print(f'muS = muI = 1, muR = 2, gam = del = 1e4, nu = 1e6: k = {k:.4f}, a - tau nu = {A:.3f}, 2 q1 = {2*q1:.3f}')
rng = np.random.default_rng(0); bad = [0, 0]
for _ in range(100000):
    mS, mI, mR = np.exp(rng.normal(size=3)); g, d, nu = 1e5*np.exp(2*rng.normal(size=3)); A, q1, k = both(mS, mI, mR, g, d, nu); lim = 1+d/(d+nu)
    if abs(k-1) > 1e-2: bad[0] += (A <= q1) != (k <= 1)
    if abs(k-lim) > 1e-2: bad[1] += (A <= 2*q1) != (k <= lim)
print('100,000 random cities: (K) differs from k <= 1:', bad[0], ' (Z) differs from k <= 1 + del/(del+nu):', bad[1])

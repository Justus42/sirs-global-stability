"""Where is the linear response of -x to the number of new infections J passive?  (SATZ.md, section 2)

With births absorbed: Re P(i w) >= 0 for all w, where -xh = P(d/dt) (J - J*).  The numerator of Re P is
nu w^4 + c1 w^2 + c0.  First part exact, second part a floating point scan over rates e^(-3) to e^3.
"""
import numpy as np
import sympy as sp

al, ka, ga, de, nu = sp.symbols('alpha kappa gamma delta nu', positive=True)
w = sp.symbols('w', real=True)
r, A, lam = al + ka, nu + de, sp.I * w
num = (lam + r) * (lam + ga) + de * (lam + ga + al)
den = (lam + A) * (lam + r) * (lam + ga)
c = sp.Poly(sp.expand(sp.re(sp.expand(num * sp.conjugate(den)))), w).all_coeffs()
c1 = nu * (r**2 + ga**2) + de * (ka * (r + A) - al * ga)
assert c[0] == nu and c[1] == c[3] == 0 and sp.expand(c[2] - c1) == 0
assert sp.expand(c[4] - A * r * ga * (r * ga + de * (ga + al))) == 0
print('exact: numerator = nu w^4 + [nu (r^2+gamma^2) + delta (kappa (r+nu+delta) - alpha gamma)] w^2 + positive')

rng = np.random.default_rng(1)
n = 400000
a, k, g, d, v = np.exp(rng.uniform(-3, 3, (5, n)))
for name, k_, v_ in (('nu > 0, kappa > 0', k, v), ('nu = 0', k, 0 * v), ('nu = 0, kappa = 0', 0 * k, 0 * v), ('kappa = 0', 0 * k, v)):
    r_ = a + k_
    C1 = v_ * (r_**2 + g**2) + d * (k_ * (r_ + v_ + d) - a * g)
    C0 = (v_ + d) * r_ * g * (r_ * g + d * (g + a))
    ok = (C1 >= 0) | (C1**2 <= 4 * v_ * C0)
    fast = v_ >= g * r_ / (a + g)
    print(f'{name}: passive in {ok.mean():.1%} of rates' + (f', in {ok[fast].mean():.1%} of those with nu >= Gamma' if fast.any() else ''))

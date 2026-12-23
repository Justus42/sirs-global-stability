"""Exact check: which cities of the 400-city network violate (6) and (H*) of Tang, Teng and Jiang (2015).

Rates copied by hand from `net` in lean/SIRS/Unordered/Counterexample/Network.lean, K = 10^32.
For f(S) = S, (H*) becomes muS S* >= delta R* (their Corollary 2).
"""
from fractions import Fraction as F

K, m, c = F(10**32), F(399, 2000), F(2847, 10**6)


def city(name, mu_s, gamma, mu_i, delta, mu_r, x, pressure):
    y = x * pressure / (gamma + mu_i)
    z = gamma * y / (delta + mu_r)
    assert min(mu_s, gamma, mu_i, delta, mu_r) > 0
    assert mu_s * x + mu_i * y + mu_r * z == mu_s  # births = deaths at the equilibrium
    print(f"{name}: (6) {mu_s <= min(mu_i, mu_r)}, (H*) {mu_s * x >= delta * z}, "
          f"muS S*/(delta R*) = {float(mu_s * x / (delta * z)):.3e}, muS/muI = {float(mu_s / mu_i):.3e}, "
          f"size at the equilibrium = {float(x + y + z):.3e}")


xm, xc = K / (K + 1), 1 / (1 + c * K)
city("M", K, K - m / K, m / K, K * (K**2 - 2 * m) / (K**2 - m), K * m / (K**2 - m), xm, K**2 / (2 * m))
city("C", 1 / K, K / 2, K / 2, 2 * K / (c * K + 1), K * (c * K - 1) / (c * K + 1), xc, c + 1 / K)
print(f"R0 = {float(1 / (xm * xc)) ** 0.5:.3e}")

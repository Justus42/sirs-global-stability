"""How much of what was open for kappa < gamma does theorem 2 cover?  Depends on how rates are drawn, so only a hint.

Rates with births absorbed, log-uniform in e^(-L) to e^L, kappa = 0 in a third of the draws, R0 - 1 log-uniform in 0.01 to 100.
"Open before" = none of: nu <= kappa (pull request 56), (B) of vermutung-15-rest, vermutung-15-schwelle,
vermutung-15-lange-immunitaet.  The theorem for small q in vermutung-15 is not counted.
"""
import numpy as np

rng = np.random.default_rng(5)
for L in (1, 2, 3):
    al, k, g, d, v = np.exp(rng.uniform(-L, L, (5, 10**6)))
    k, g = np.minimum(k, g) * (rng.random(k.size) < 2 / 3), np.maximum(k, g)
    R0 = 1 + np.exp(rng.uniform(np.log(.01), np.log(100), k.size))
    r, A = al + k, v + d
    T, G, Gam, s = (r + d + d * al / g) / A, 1 + (r - v) / g, g * r / (al + g), r + g
    known = v <= k
    known |= (v <= r) & (T <= G) & (G <= T + 2) & ((T - 2)**2 + (G - 2)**2 < 4)
    known |= (G > 0) & (R0 <= 1 + T / (T + G))
    known |= (6 * d <= Gam) & (v <= Gam) & (A <= 4 * g)
    N = v * ((s - Gam)**2 / (Gam + d) - (Gam - k)) + k * (s + d) >= (al + g) * (Gam - 2 * np.sqrt(Gam * v))
    a = N & (np.sqrt(R0) <= 1 + 2 * v / d)
    b = N & (v >= Gam) & (np.sqrt(R0) <= 1 + 2 * np.maximum(s, v) / d)
    c = (v >= Gam) & ((Gam - k) * (Gam + d) * (s + d + v - Gam) <= (v - Gam) * (s - Gam)**2)
    new = a | b | c
    for name, reg in (('nu >= Gamma', v >= Gam), ('kappa < nu < Gamma', (v < Gam) & (v > k))):
        o = reg & ~known
        print(f'L = {L}, {name}: open before {o.sum() / reg.sum():.0%} of draws, of these now covered {new[o].mean():.0%}')

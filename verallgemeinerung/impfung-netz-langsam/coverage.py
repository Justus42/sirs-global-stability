"""How much of the range kappa <= gamma is covered?  Shares depend on the way rates are drawn."""
import numpy as np

rng = np.random.default_rng(5)
for L in (1.5, 3, 5):
    n = 1_000_000
    al, ga, de, nu = np.exp(rng.uniform(-L, L, (4, n)))
    ka = ga * rng.random(n)
    G = (al + ka) * ga / (al + ga)
    d = (de * (ga - ka) <= G * np.minimum(al + ka, ga)) & ((nu <= G) | (de <= G))
    old = (nu <= ka)
    b = (ka <= nu) & (ka + de <= al + ga) & ((5 * de <= 6 * nu) | ((de <= 2 * nu) & (50 * de <= al + ga)))
    long = de <= G
    print(f"rates e^-{L}..e^{L}: known before {np.mean(old | b):.3f}, (d) {np.mean(d):.3f}, together {np.mean(d | old | b):.3f};"
          f"  immunity longer than infection: before {np.mean((old | b)[long]):.3f}, together {np.mean((d | old | b)[long]):.3f}")

print("example: latency 5 d, infectious 7 d, immunity 365 d")
al, ka, ga, de = 1 / 5, 0, 1 / 7, 1 / 365
G = (al + ka) * ga / (al + ga)
print(f"  1/Gamma = {1/G:.1f} d; (d) for every nu needs immunity >= {max(1/G, (ga-ka)/(G*min(al+ka, ga))):.1f} d")
al, ga = 1 / 5, 1
G = al * ga / (al + ga)
print(f"example: latency 5 d, infectious 1 d: 1/Gamma = {1/G:.1f} d; needs immunity >= {max(1/G, ga/(G*min(al, ga))):.1f} d")

"""Remark to theorem 2: in a city of type C with a = 0 and fast switching p = 1/mean(phi). Another convex H with H''(1) = 1 violates mean H(phi) >= mean H(v)."""
import numpy as np
rng = np.random.default_rng(0)
for name, H in (('h', lambda u: u-1-np.log(u)), ('(u-1)^2/2', lambda u: (u-1)**2/2), ('u ln u - u + 1', lambda u: u*np.log(u)-u+1), ('1/u + u - 2, half', lambda u: (1/u+u-2)/2)):
    m = np.inf
    for _ in range(100000):
        f = np.exp(rng.normal(size=2)*rng.choice([.2, 1])); w = rng.random(); w = np.array([w, 1-w]); v = f/(w@f); m = min(m, w@(H(f)-H(v)))
    print(f'{name}: smallest mean H(phi) - H(v) {m:+.3e}')

"""Floating-point check of `endemicLevel` and of formulas (1)-(3) of BEWEIS.md at random networks. A hint, no proof."""
import numpy as np
rng = np.random.default_rng(1)
worst = dict(eq=0, unique=0, balance=0, one=0, lemmaB=np.inf); used = 0
while used < 300:
    n = rng.integers(1, 6)
    c, d = np.exp(rng.uniform(-3, 2, (2, n))); m = np.where(rng.random(n) < .5, 0, np.exp(rng.uniform(-4, 1, n)))
    K = np.exp(rng.uniform(-3, 2, (n, n))) * (rng.random((n, n)) < .6)
    if not (np.linalg.matrix_power(np.eye(n) + (K > 0), n) @ K > 0).all(): continue
    K *= (1 + np.exp(rng.uniform(-3, 2))) / max(abs(np.linalg.eigvals(K))); used += 1
    T = (c + d + m) / ((c + m) * (d + m))
    sols = []
    for start in range(3):           # q = K q / (1 + T K q) is monotone and concave
        q = np.exp(rng.uniform(-8, 3, n))
        for _ in range(200000):
            f = K @ q; new = f / (1 + T * f)
            if abs(new - q).max() < 1e-16 * new.max(): break
            q = new
        sols.append(q)
    worst['unique'] = max(worst['unique'], max(abs(s / sols[0] - 1).max() for s in sols))
    q = sols[0]; F = K @ q; rho = 1 - T * q; y = q / (c + m); z = c * y / (d + m)
    # equilibrium of the classical network that Main.lean uses
    W = K * (c + m); g = c + m; dl = (c + m) * (d + m) / c
    r = np.concatenate([(1 - y - z) * (W @ y) - g * y, g * y - dl * z, 1 - y - z - rho]); worst['eq'] = max(worst['eq'], abs(r).max())
    worst['one'] = max(worst['one'], abs(q / ((1 - rho) * (m + c * d / (c + d + m))) - 1).max())
    B = rho[:, None] * K             # weights: v B = v
    w, V = np.linalg.eig(B.T); k = np.argmin(abs(w - 1)); v = V[:, k].real; v /= v.sum()
    assert (v > 0).all(); worst['balance'] = max(worst['balance'], abs(v @ B - v).max())
    # loss D of (3) at random states of every city
    S = rng.random((2000, n)); Z = np.exp(rng.uniform(-6, 0, (2000, n))); zs = c * (1 - rho) / (c + d + m); Kc = d * (1 - rho) / (c + d + m)
    D = q * np.log(S / rho) - (m * (1 - S) + d * Z) * (1 - rho / S) - Kc * (1 - zs / Z) * (c * (1 - S) - (c + d + m) * Z)
    worst['lemmaB'] = min(worst['lemmaB'], D.min())
print(used, 'networks;', ', '.join(f'{k} {v:.1e}' for k, v in worst.items()))

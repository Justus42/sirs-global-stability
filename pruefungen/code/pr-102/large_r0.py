"""Follow-up at 633bc68: does (B) always fail for large R0? One open city or networks, saturating g included, W = R0 W1 with growing R0.
Prints how many cities satisfy (B) at each R0, and the smallest z*/(limit value) and largest x*/x0 seen. Floating point: a hint."""
import numpy as np
rng = np.random.default_rng(633); T = 3000; nets = []
for _ in range(T):
    n = rng.integers(1, 5); q = 10**rng.uniform(-1.5, 1.5, (n, 6)); q[:, 5] *= rng.random(n) < .6
    W = np.exp(1.5*rng.normal(size=(n, n)))*(rng.random((n, n)) < .5); W[np.arange(n), (np.arange(n) + 1) % n] += 1
    nets.append((q, W, 10**rng.uniform(-1, 1, (n, n)), rng.integers(0, 3, (n, n))))
for R0 in (1.001, 1.1, 2, 10, 1e2, 1e4, 1e6, 1e8):
    holds = cities = 0; xm = 0; zm = 9
    for q, W1, C, kind in nets:
        mS, mI, mR, g, d, nu = q.T; a, r, e = mS + nu, g + mI, d + mR; L, M = d*mI + g*mR + mI*mR, mS*e + nu*mR; x0, t = mS*e/M, L/M
        B = e*M + a*r*r + g*d*(r + a + e); eps = np.minimum(np.minimum(a, r*M/L), B/(r*r + e*e + 2*g*d))
        W = W1*R0/abs(np.linalg.eigvals(x0[:, None]*W1/r)).max(); y = x0/t
        for _ in range(3000 if R0 < 1.05 else 200):
            F = (W*np.where(kind == 0, y, np.where(kind == 1, y/(1 + C*y), np.minimum(y, 1/C)))).sum(1); y = x0*F/(r + t*F)
        x = x0*r/(r + t*F); z = (g*y + nu*x)/e; P = mS/(a*x)
        ok = np.where(P >= 1, (F < eps*(1 + P)) & (F < 2*(eps - a + a*P)), F < 2*eps*P)
        holds += ok.sum(); cities += len(q); xm = max(xm, (x/x0).max()); zm = min(zm, (z/(g*x0/t/e)).min())
    print(f'R0 = {R0:g}: (B) holds in {holds} of {cities} cities, largest x*/x0 {xm:.1e}, smallest z*/limit {zm:.3f}')

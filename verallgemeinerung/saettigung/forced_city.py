"""One SIRS city (mu = 0, gamma = 1) driven by a periodic force lambda(t) = F* phi(t).  Largest ratio
  mean h(pi) / mean h(phi),   pi = [y/(1-y)] / [y*/(1-y*)],   h(r) = r-1-ln r,
found by random local search over delta, F*, period and the shape of phi.  A ratio <= 1 for every phi is what a
proof of global convergence under (C) for networks would need.  Hint, not a proof.   python3 forced_city.py SEED SECONDS
Splitting scheme; cases with coarse steps or tiny forcing (mean h(phi) < 0.03) are discarded.
Control: with pi replaced by [y/(1-y)]^2 normalised, the ratio must exceed 1."""
import sys, time
import numpy as np
rng = np.random.default_rng(int(sys.argv[1])); secs = float(sys.argv[2]); power = 2 if len(sys.argv) > 3 else 1
h = lambda r: r - 1 - np.log(r); B, N, NC = 500, 400, 6; t = np.arange(N) / N
shape = np.array([np.ones(N)] + [w(2 * np.pi * k * t) for k in (1, 2, 3) for w in (np.cos, np.sin)])


def ratio(c, D, F, T):
    ph = c @ shape; ys = 1 / (1 + 1 / D + 1 / F); x, z, y = ys / F, ys / D, ys.copy(); dt = T / N
    f = np.exp(np.clip(ph, -30, 30)) * F[:, None]; az, ay = 1 - np.exp(-D * dt / 2), 1 - np.exp(-dt / 2); ps = ys / (1 - ys)
    for _ in range(NC):
        gain = np.zeros(B); cost = np.zeros(B)
        for k in range(N):
            for half in (0, 1):
                dz, dy = z * az, y * ay; z, x, y = z - dz + dy, x + dz, y - dy
                if half == 0: dx = x * (1 - np.exp(-f[:, k] * dt)); x, y = x - dx, y + dx
            gain += h(np.maximum((y / (x + z) / ps) ** power, 1e-300)); cost += h(np.exp(np.clip(ph[:, k], -30, 30)))
    bad = (T / N * (1 + D + F) > .5) | (NC * T * np.minimum(1, np.minimum(D, F)) < 5) | (np.abs(ph).max(1) > 25) | (cost / N < .03) | (D > 60) | (F > 60)
    g = gain / np.maximum(cost, 1e-300); return np.where(bad | ~np.isfinite(g), -1, g)


t0 = time.time(); D, F = 10 ** rng.uniform(-1, 1.7, (2, B)); T = 10 ** rng.uniform(0, 1.5, B)
c = rng.normal(0, 1, (B, 7)) * 10 ** rng.uniform(-1.5, .5, (B, 1)); g = ratio(c, D, F, T); sc = np.full(B, .4)
while time.time() - t0 < secs:
    c2 = c + rng.normal(0, 1, c.shape) * sc[:, None] * np.maximum(.1, np.abs(c).mean(1))[:, None]
    z = np.exp(sc[:, None] * rng.normal(0, .5, (B, 3))); D2, F2, T2 = D * z[:, 0], F * z[:, 1], T * z[:, 2]
    g2 = ratio(c2, D2, F2, T2); ok = g2 > g
    c[ok], D[ok], F[ok], T[ok], g[ok] = c2[ok], D2[ok], F2[ok], T2[ok], g2[ok]
    sc = np.where(ok, np.minimum(1, sc * 1.3), np.maximum(.03, sc * .93))
print(f"seed {sys.argv[1]}, power {power}: largest ratio {g.max():.5f}, {np.sum(g > 0)} cases counted, best at delta {D[g.argmax()]:.3g}, F* {F[g.argmax()]:.3g}, period {T[g.argmax()]:.3g}")

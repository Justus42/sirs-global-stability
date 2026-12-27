"""Reviewer check of Satz 1 (PR 383): lower bound on the spread of zeta."""
import mpmath as mp
import numpy as np

mp.mp.dps = 30
L = mp.mpf(1)
beta = 2 * L**2 / mp.pi**2
print("Fourier sine coefficients of z^2 - Lz + beta: quadrature minus claimed d_m")
for m in range(1, 8):
    c = 2 / L * mp.quad(lambda z: (z**2 - L * z + beta) * mp.sin(m * mp.pi * z / L), mp.linspace(0, L, m + 1))
    claim = 8 * L**2 / (mp.pi**3 * m) * (1 - mp.mpf(1) / m**2) if m % 2 else mp.mpf(0)
    print(f"  m={m}  {mp.nstr(c, 12):>20}  diff {mp.nstr(c - claim, 3)}")

dens = lambda z: mp.pi * (1 - z) * mp.sin(mp.pi * z)
m0, m1, m2 = (mp.quad(lambda z: z**k * dens(z), [0, 1]) for k in range(3))
print("extremal law: mass", mp.nstr(m0, 15), " E zeta^2/T^2 - pi^2/8 =", mp.nstr(m2 / m1**2 - mp.pi**2 / 8, 3))
P = lambda z: (1 - z) * mp.cos(mp.pi * z) + mp.sin(mp.pi * z) / mp.pi
err = max(abs(P(z) - mp.quad(dens, [z, 1])) for z in mp.linspace(0, 1, 11))
print("  P formula error", mp.nstr(err, 3))
vals = [mp.quad(lambda t: P(t) * mp.cos(w * t), mp.linspace(0, 1, 12)) for w in mp.linspace(0.1, 80, 300)]
half = [(mp.quad(lambda x: mp.cos(mp.pi * x) * mp.cos(w * x), mp.linspace(-0.5, 0.5, 12)))**2 for w in mp.linspace(0.1, 80, 300)]
print("  min Re P^ on [0.1,80]:", mp.nstr(min(vals), 3), "  max |Re P^ - half the square|:",
      mp.nstr(max(abs(v - h) for v, h in zip(vals, half)), 3))

# Positive definite non-increasing P: closed under scaling, mixtures and products, so (b) holds by construction.
rng = np.random.default_rng(1)
t = np.linspace(0, 1, 20001)
Pe = (1 - t) * np.cos(np.pi * t) + np.sin(np.pi * t) / np.pi
def draw():
    P = np.ones_like(t)
    for _ in range(rng.integers(1, 4)):
        w = rng.dirichlet(np.ones(3)) if rng.random() < .7 else np.array([1., 0, 0])
        s = rng.uniform(1, 6, 3)  # every factor vanishes before t = 1
        kinds = rng.integers(0, 3, 3)
        Q = 0
        for wi, si, k in zip(w, s, kinds):
            x = t * si
            Q = Q + wi * (np.interp(x, t, Pe, right=0) if k < 2 else np.maximum(1 - x, 0))
        P = P * Q
    return P
trap = lambda f: np.sum((f[1:] + f[:-1]) / 2) * t[1]
r = []
for _ in range(20000):
    P_ = draw()
    r.append(2 * trap(t * P_) / trap(P_)**2)
print(f"20000 random laws with (b): min E zeta^2/T^2 = {min(r):.6f}, bound {np.pi**2/8:.6f}")

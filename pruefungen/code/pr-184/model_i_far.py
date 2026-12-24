"""PR 184, model I: large one-way rings from far starts (numerical hint only), rates that destabilise model C and random ones."""
import numpy as np
from scipy.integrate import solve_ivp
rng = np.random.default_rng(8)
bad = 0
res = []
for trial in range(24):
    n = 40
    if trial < 6:
        mu, nu, dl, al, ka, ga, da, dy, eta = .05, 0, 30, .02, .1, 9, 30, .5, rng.choice([0, 5.])
        F = 2.5 * 10 ** rng.uniform(-1, 1)
    else:
        mu, dl, al, ka, ga, da, dy = np.exp(rng.uniform(-2.5, 2.5, 7)); nu = rng.choice([0, 1]) * np.exp(rng.uniform(-2, 2)); eta = rng.choice([0, 1]) * np.exp(rng.uniform(-2, 2))
        F = np.exp(rng.uniform(-2, 3))
    r, rho, e = al + ka + mu + da, ga + mu + dy, dl + mu + eta
    a = F / r; y = al * a / rho; z = (nu + ka * a + ga * y) / e; L = mu + nu + F - dl * z
    def f(t, u):
        x, a_, y_, z_ = u.reshape(4, n)
        J = F / y * x * np.roll(y_, 1)
        return np.concatenate([L - (mu + nu) * x + dl * z_ - J, J - r * a_, al * a_ - rho * y_, ka * a_ + ga * y_ + nu * x - e * z_])
    A = np.array([[-mu - nu - F, 0, 0, dl], [F, -r, 0, 0], [0, al, -rho, 0], [nu, ka, ga, -e]])
    sl = 9
    for k in range(n):
        B = A.astype(complex); th = np.exp(2j * np.pi * k / n) * F / y
        B[0, 2] -= th; B[1, 2] += th
        sl = min(sl, -np.linalg.eigvals(B).real.max())
    T = 25 / sl
    eq = np.repeat([1, a, y, z], n)
    s = solve_ivp(f, (0, T), eq * np.exp(rng.uniform(-7, 2, 4 * n)), "LSODA", rtol=1e-8, atol=1e-13 * eq.min() / max(eq.min(), 1e-3), t_eval=[T])
    d = abs(s.y[:, -1] / eq - 1).max()
    res.append(d); bad += d > 1e-3
print("model I, one-way rings of 40 equal cities, starts between e^-7 and e^2 times equilibrium: runs %d, not at the equilibrium at the end %d, largest distance %.1e" % (len(res), bad, max(res)))

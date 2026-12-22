"""Consistency of features: d/dt value = raw, and the quadratic forms at the equilibrium."""
import numpy as np

from adversary import decode, sample_states
from family import System, family

rng = np.random.default_rng(0)
W, g, d = np.exp(rng.normal(size=(2, 2))) * 4, np.array([1.3, .7]), np.array([.2, .4])
S = System(W, g, d, family("q+logs+logx+logz+entz+cub+r2+r3+hr+hrx+kq+k3+kr"))
y = S.y * np.exp(rng.normal(size=(300, 2)) * .3)
z = S.z * np.exp(rng.normal(size=(300, 2)) * .1)
ok = (1 - y - z).min(1) > .02
y, z = y[ok], z[ok]
F = lambda y, z: ((1 - y - z) * (y @ W.T) - g * y, g * y - d * z)
dy, dz = F(y, z)
val, phi = (lambda y, z: S.value(y, z, 1 - y - z)), (lambda y, z: S.phi(y, z, 1 - y - z))
e = 1e-6
num = (val(y + e * dy, z + e * dz) - val(y - e * dy, z - e * dz)) / (2 * e)
print("flow derivative, max rel. error", np.max(abs(num - phi(y, z)).max(0) / abs(num).max(0)))
D = rng.normal(size=(20, 4))
for e in (1e-3, 1e-4, 1e-5):  # the error must shrink like e
    near = phi(S.y * (1 + e * D[:, :2]), S.z * (1 + e * D[:, 2:])) / e ** 2
    print("quadratic form, step", e, "error", np.max(abs(near - np.einsum("kij,mi,mj->mk", S.quad, D, D)) / S.scale))

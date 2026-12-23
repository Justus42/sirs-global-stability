"""Second route for the ring example: Jacobian of the full ODE of 4 cities (252 states), floating point."""
import numpy as np
from common import *
M, Tv, T, p, lam = 60, 120.0, .2, .75, 14.0; n = 4
R0 = 1 + p * Tv + lam * (1 + T); s, i = 1 / R0, lam / R0; q = M / Tv; m = 3 + M
B = np.roll(np.eye(n), 1, axis=0) * R0                     # city k is infected by city k-1 only
def rhs(u):
    U = u.reshape(n, m); f = B @ U[:, 1]; d = np.zeros_like(U); S, I, R, V = U[:, 0], U[:, 1], U[:, 2], U[:, 3:]
    d[:, 0] = -S * f - p * S + R / T + q * V[:, -1]; d[:, 1] = S * f - I; d[:, 2] = I - R / T
    d[:, 3:] = -q * V; d[:, 3] += p * S; d[:, 4:] += q * V[:, :-1]; return d.ravel()
u = np.tile(np.r_[s, i, i * T, np.full(M, p * s / q)], n)
assert abs(rhs(u)).max() < 1e-12 and abs(u.reshape(n, m).sum(1) - 1).max() < 1e-12
J = np.array([(rhs(u + e) - rhs(u - e)) / 2 for e in np.eye(n * m)]).T
ev = np.linalg.eigvals(J); print("R0", R0, "eigenvalues with Re > 1e-9:", ev[ev.real > 1e-9])
w = np.linspace(1e-4, 5, 200001); print("min (B)", (1 + curve_hat(1j * w, [(1, T, 1.)]).real).min(), "min (B_v)", (1 + p * curve_hat(1j * w, [(1, Tv, 60.)]).real).min())
print("one city alone, same R0: unstable roots", unstable(lam, [(1, T, 1.)], p, [(1, Tv, 60.)]))

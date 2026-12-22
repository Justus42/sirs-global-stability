"""Equilibrium, Jacobian, rate a*, growth r and R0 for the network SIRS model (check of PR 55, own code)."""
import numpy as np


def endemic(W, ga, de):
    """Equilibrium by monotone iteration from above, polished by Newton on y."""
    k = 1 + ga / de
    y = 1 / k
    for _ in range(3000):
        s = W @ y / ga
        y = s / (1 + k * s)
    for _ in range(50):
        F = (1 - k * y) * (W @ y) - ga * y
        A = (1 - k * y)[:, None] * W - np.diag(k * (W @ y) + ga)
        y = y - np.linalg.solve(A, F)
    return y


def jac(W, ga, de, y=None):
    y = endemic(W, ga, de) if y is None else y
    f, x = W @ y, 1 - y * (1 + ga / de)
    return np.block([[x[:, None] * W - np.diag(ga + f), -np.diag(f)], [np.diag(ga), -np.diag(de)]]), f, x, y


rate = lambda *P: -np.linalg.eigvals(jac(*P)[0]).real.max()
grow = lambda W, ga: np.linalg.eigvals(W - np.diag(ga)).real.max()
rho = lambda W, ga: np.abs(np.linalg.eigvals(W / ga[:, None])).max()

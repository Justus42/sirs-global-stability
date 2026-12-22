"""Network SIRS model: parameter sampling, endemic equilibrium, Jacobian.

    y_i' = x_i * sum_j W_ij y_j - gamma_i y_i
    z_i' = gamma_i y_i - delta_i z_i,      x_i = 1 - y_i - z_i
"""
import numpy as np

# Log-uniform ranges for (off-diagonal and diagonal) W, gamma, delta.
DISTRIBUTIONS = {
    "moderate": dict(W=(0.1, 10.0), gamma=(0.1, 10.0), delta=(0.1, 10.0)),
    "wide": dict(W=(0.01, 100.0), gamma=(0.1, 10.0), delta=(1e-3, 10.0)),
    "slow": dict(W=(0.1, 100.0), gamma=(0.3, 3.0), delta=(1e-3, 1e-1)),
    "extreme": dict(W=(1e-3, 1e3), gamma=(1e-2, 1e2), delta=(1e-4, 1e-1)),
}


def log_uniform(rng, bounds, size):
    return np.exp(rng.uniform(np.log(bounds[0]), np.log(bounds[1]), size))


def spectral_radius(W, gamma):
    return max(abs(np.linalg.eigvals(W / gamma[:, None])))


def sample_parameters(rng, n, distribution, topology="full"):
    """Rejection-sample (W, gamma, delta) with R0 > 1. W is irreducible."""
    d = DISTRIBUTIONS[distribution]
    while True:
        W = log_uniform(rng, d["W"], (n, n))
        if topology == "cycle":  # directed ring, no within-city infection
            W = W * np.roll(np.eye(n), 1, axis=1)
        elif topology == "sparse":  # directed ring plus random further links
            W = W * ((np.roll(np.eye(n), 1, axis=1) > 0) | (rng.random((n, n)) < 0.3))
        gamma = log_uniform(rng, d["gamma"], n)
        delta = log_uniform(rng, d["delta"], n)
        if spectral_radius(W, gamma) > 1:
            return W, gamma, delta


def equilibrium(W, gamma, delta):
    """Endemic equilibrium (R0 > 1): positive fixed point of the increasing,
    concave map y_i -> g_i / (gamma_i + (1 + gamma_i/delta_i) g_i), g = W y.

    Newton from above on G(y) = y - F(y) is monotone here, so no start guess
    is needed.
    """
    kappa = 1 + gamma / delta
    y = 1 / kappa  # upper bound of F
    n = len(y)
    for _ in range(500):
        g = W @ y
        F = g / (gamma + kappa * g)
        dF = (gamma / (gamma + kappa * g) ** 2)[:, None] * W
        step = np.linalg.solve(np.eye(n) - dF, y - F)
        y_new = y - step
        if np.any(y_new <= 0):
            raise ArithmeticError("Newton iteration left the positive orthant")
        done = np.max(abs(step) / y_new) < 1e-14
        y = y_new
        if done:
            break
    g = W @ y
    y = g / (gamma + kappa * g)
    x = gamma * y / (W @ y)
    z = gamma * y / delta
    if np.max(abs(x + y + z - 1)) > 1e-9:
        raise ArithmeticError("equilibrium not accurate")
    return x, y, z


def jacobian(W, gamma, delta, x, y):
    """Jacobian in the coordinates (y, z)."""
    g = W @ y
    return np.block([
        [x[:, None] * W - np.diag(gamma + g), -np.diag(g)],
        [np.diag(gamma), -np.diag(delta)],
    ])

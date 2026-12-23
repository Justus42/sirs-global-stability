"""Search for an unstable equilibrium: maximise max Re(lambda) / |lambda| over all rates (floating point).
Control: the same search with loss of immunity in K stages must find instability."""
import numpy as np
from scipy.optimize import minimize
from local_jac import jac


def worst(x, K):
    x = np.clip(x, -12, 12)
    J = jac(np.exp(x), K)
    if J is None or not np.isfinite(J).all():
        return 1.
    w = np.linalg.eigvals(J)
    # the sum of all fractions gives the eigenvalue -mu; drop it
    w = np.delete(w, np.argmin(abs(w + np.exp(x[7]))))
    k = np.argmax(w.real)
    if abs(w[k]) < 1e-9 * abs(w).max():
        return 1.
    return -w[k].real / abs(w[k])


for K, runs in ((1, 700), (3, 60)):
    rng = np.random.default_rng(K)
    best, pos = 9., 0
    for _ in range(runs):
        r = minimize(worst, rng.normal(size=8) * 3, args=(K,), method="Nelder-Mead", options=dict(maxiter=1500))
        best = min(best, r.fun)
        pos += r.fun < -1e-6
    print(f"{K} immune stage(s): {runs} searches, {pos} find Re > 0, smallest -Re/|lambda| = {best:.3g}", flush=True)

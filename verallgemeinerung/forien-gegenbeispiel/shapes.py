"""Shapes of gradual loss that start right at recovery (no fully protected phase). Floating point only (a hint, no proof).
Mean infectivity ~ exp(-t), recovery after an Exp(1) time, then every person has susceptibility gamma(x), x = time since recovery:
  linear: min(x/W, 1);   square: min((x/W)^2, 1);   exponential: 1 - exp(-x/W).
T = mean loss time int (1-gamma). Largest real part of the oscillating roots of the characteristic equation."""
import sys
import numpy as np
from boundary import growth
from scipy.optimize import brentq
gx, gw = np.polynomial.legendre.leggauss(8)


def make(shape, T, R0):
    W = {"linear": 2 * T, "square": 1.5 * T, "exponential": T}[shape]
    if shape == "exponential": gam = lambda x: -np.expm1(-x / W); ig = lambda x: x + W * np.expm1(-x / W)
    else:
        p = 1 if shape == "linear" else 2
        gam = lambda x: np.minimum(x / W, 1) ** p
        ig = lambda x: np.where(x < W, W / (p + 1) * np.minimum(x / W, 1) ** (p + 1), x - W * p / (p + 1))
    # composite Gauss rule with W as a break point
    def rule(X):
        k = max(2, int(np.ceil(W / 2))); br = np.concatenate([np.linspace(0, W, k + 1), np.linspace(W, X, int(np.ceil((X - W) / 2)) + 1)[1:]])
        h = np.diff(br) / 2; m = br[:-1] + h
        return (m[:, None] + h[:, None] * gx).ravel(), (h[:, None] * gw).ravel()
    x, w = rule(2.7 * T + 40 / ((R0 - 1) / (1 + T)))
    F = brentq(lambda F: F * (1 + (w * np.exp(-F * ig(x))).sum()) - R0, 1e-6, 1e3)
    G = np.exp(-F * ig(x)); ga = gam(x)
    # inner integral J(a) = int_0^a gamma(u) exp(-z(a-u)) du in closed form
    def J(z):
        if shape == "exponential": return -np.expm1(-z * x) / z - (np.exp(-x / W) - np.exp(-z * x)) / (z - 1 / W)
        y = np.minimum(x, W); e = np.exp(-z * y)
        v = (y / z - (1 - e) / z**2) / W if p == 1 else (y**2 / z - 2 * y / z**2 + 2 * (1 - e) / z**3) / W**2
        return np.where(x <= W, v, v * np.exp(-z * (x - y)) - np.expm1(-z * (x - y)) / z)
    def chi(z):
        f = 1 / (1 + z)
        return (1 - f) / z + f * (w * G * np.exp(-z * x)).sum() - F * f * (w * G * J(z)).sum()
    return chi


if __name__ == "__main__":
    for shape in sys.argv[1:] or ("linear", "square", "exponential"):
        for T in (5, 20, 50):
            print("%-12s T=%3d " % (shape, T), "  ".join("R0=%.1f: %+.4f" % (R0, growth(make(shape, T, R0))) for R0 in (1.5, 2, 3, 5)), flush=True)

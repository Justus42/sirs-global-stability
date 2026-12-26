"""Check of Theorem 1: the inequality (*) fails although Re P^(i w) >= 0.

Protection time zeta: with probability 1-delta an odd number n (weight q^n/(n A), A = artanh q)
plus a triangular jitter on [-w, w]; with probability delta an exponential time with rate pi.
delta = 1/(1 + A w).  One sharp pulse of infections per period 2.

Psi = ln<J/S> + <ln S> - ln<J>;  (*) says Psi >= 0.
"""
import numpy as np

W = 0.2


def cdf_folded(t, w, d):
    """Fraction of the immunity lost up to phase t in (0, 2), all earlier pulses included."""
    x = (t - 1) / w
    tri = np.where(x < -1, 0, np.where(x > 1, 1, np.where(x < 0, (1 + x) ** 2 / 2, 1 - (1 - x) ** 2 / 2)))
    return (1 - d) * tri + d * -np.expm1(-np.pi * t) / -np.expm1(-2 * np.pi)


def psi(A, w, k, n=200000):
    """S is proportional to 1/k + cdf; k is the ratio (loss in the pulse)/(rest after the pulse)."""
    d = 1 / (1 + A * w)
    t = (np.arange(n) + 0.5) * 2 / n
    return np.log(np.log(1 + k)) + np.log(1 / k + cdf_folded(t, w, d)).mean()


def min_re(A, w):
    """Smallest value of w * Re P^(i w) = E sin(w zeta) on a grid."""
    d = 1 / (1 + A * w)
    x = np.concatenate([np.linspace(1e-4, 130, 1300001), np.linspace(130, 5000, 2000001)])
    odd = 0.5 * np.arctan2(2 * np.tanh(A) * np.sin(x), 1 / np.cosh(A) ** 2) / A
    return ((1 - d) * odd * np.sinc(x * w / (2 * np.pi)) ** 2 + d * np.pi * x / (np.pi ** 2 + x ** 2)).min()


print("    A      delta   min E sin(w zeta)   best k      Psi")
for A in (10, 30, 50, 60, 100, 200, 300):
    ks = np.geomspace(1, 1e6, 61)
    v = [psi(A, W, k, 20000) for k in ks]
    k = ks[int(np.argmin(v))]
    print(f"{A:5d}  {1/(1+A*W):9.5f}  {min_re(A, W):12.3e}  {k:12.1f}  {psi(A, W, k):9.5f}")

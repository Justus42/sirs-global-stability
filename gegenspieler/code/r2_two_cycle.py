"""Test of the elementary argument in runde-02-klassisch.md, section 3 (n cities, delta_i > gamma_i).

It says: upper and lower limits (Y, y) of a persistent solution satisfy, with D = gamma/delta,
  gamma Y <= (1 - Y - D y) (W Y)   and   gamma y >= (1 - y - D Y) (W y),
and that this forces Y = y when all D_i < 1. The extreme pair is the limit of the alternating iteration below,
so the iteration has to close up for D < 1. Control: for D > 1 it must stay open in some cases.
"""
import numpy as np


def solve(W, g, c, y):
    """Positive solution of g y = (c - y)(W y) by monotone iteration."""
    for _ in range(4000):
        f = W @ y
        new = c * f / (g + f)
        if np.abs(new - y).max() < 1e-14:
            break
        y = new
    return new


rng = np.random.default_rng(5)
for lo, hi in ((.05, .9), (.9, .999), (1.2, 5)):
    gaps, runs = [], 0
    while runs < 200:
        n = rng.integers(2, 7)
        W = np.exp(rng.uniform(-2.3, 2.3, (n, n))) * (rng.random((n, n)) < .6)
        W[np.arange(n), (np.arange(n) + 1) % n] += np.exp(rng.uniform(-2.3, 2.3, n))   # directed ring: irreducible
        g, D = np.exp(rng.uniform(-1, 1, n)), rng.uniform(lo, hi, n)
        if max(abs(np.linalg.eigvals(W / g[:, None]))) < 1.2:
            continue
        runs += 1
        low = np.zeros(n)
        for _ in range(3000):
            up = solve(W, g, 1 - D * low, np.ones(n))
            old, low = low, solve(W, g, np.maximum(1 - D * up, 0), np.ones(n))
            if np.abs(old - low).max() < 1e-13:
                break
        gaps.append(np.abs(up - low).max())
    gaps = np.array(gaps)
    print(f"D in [{lo}, {hi}]: {runs} networks, n = 2 to 6, gap > 1e-6 in {(gaps > 1e-6).sum()}, largest gap {gaps.max():.1e}")

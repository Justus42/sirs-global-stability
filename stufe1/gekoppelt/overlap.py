"""Coupled condition B (SATZ.md here) against the classical condition B (../klassisch/SATZ.md).

Floating point, a hint. The coupled side is searched on the grid of search.py, so its numbers are
lower bounds; the classical side is an exact formula evaluated in floating point.
"""
import numpy as np

from search import DIST, ETA, draw, margin_B, setup

rng = np.random.default_rng(11)
print("120 systems each:                     both  only classical  only coupled  neither")
for dist in DIST:
    for mode in ("general", "near 5"):
        n = np.zeros((2, 2), int)
        for _ in range(120):
            W, g, d = draw(rng, dist, mode)
            x, y, z, _ = setup(W, g, d)
            q = x * z * np.array([W[0, 1], W[1, 0]]) * y[::-1] / ((g + d) * (1 - z) * y)
            classical = q[0] + q[1] / 4 <= 1 and q[1] + q[0] / 4 <= 1
            coupled = any((margin_B(W, g, d, e) > 1e-9).any() for e in ETA)
            n[int(classical), int(coupled)] += 1
        print(f"{dist:9s} {mode:26s} {n[1, 1]:4d} {n[1, 0]:15d} {n[0, 1]:13d} {n[0, 0]:8d}", flush=True)

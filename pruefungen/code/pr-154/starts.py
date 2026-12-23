"""Crude start states that use nothing from the pull request: usage starts.py kind out [args]"""
import sys, numpy as np
kind, out = sys.argv[1:3]
a = [float(s) for s in sys.argv[3:]]
n = 300
j = np.arange(n) / n
y = np.ones((n, 6))
if kind == "cos":            # travelling guess: v = 1 + amp cos, m humps, C shifted by phase
    amp, m, ph = a
    vM = 1 + amp * np.cos(2 * np.pi * m * j); vC = 1 + amp * np.cos(2 * np.pi * (m * j + ph))
    y = np.stack([1 / np.roll(vC, 1), vM, vM, 1 / vM, vC, vC], 1)
elif kind == "noise":        # equilibrium times exp(sigma N(0,1))
    s, seed = a
    y = np.exp(s * np.random.default_rng(int(seed)).standard_normal((n, 6)))
elif kind == "step":         # one part of the ring nearly without infection
    lo, width = a
    y[j < width] = [1, lo, lo, 1, lo, lo]
np.savetxt(out, y, fmt="%.17g")

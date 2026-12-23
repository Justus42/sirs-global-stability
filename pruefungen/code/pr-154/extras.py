"""Equilibrium exponents of the ring, height H of the wave, share of time with little infection. usage: extras.py wave.npy"""
import sys, numpy as np
from fourier import *
P = pars(); rows = []
for k in range(n):
    w = np.exp(-2j * np.pi * k / n); A = np.zeros((6, 6), complex)
    for c, (a, F, B, r, e, _) in enumerate(P):
        i = 3 * c; q = (4 if c == 0 else 1); f = w if c == 0 else 1
        A[i, [i, i + 2]] += [-a - F, B]; A[i, q] -= F * f; A[i + 1, [i, i + 1]] += [r, -r]; A[i + 1, q] += r * f; A[i + 2, [i + 1, i + 2]] += [e, -e]
    rows += list(np.linalg.eigvals(A))
z = np.array(rows); z = z[np.argsort(-z.real)]; print("equilibrium: slowest exponents per unit time", np.round(z[:4], 4))
X = np.load(sys.argv[1]); s = Wave((len(X) - 1) // 2, P).state(X); v = s[4]
print("H = mean(v - 1 - ln v) in C:", (v - 1 - np.log(v)).mean(), " share of the turn with v_C < 0.1:", (v < .1).mean())
print("total population of M between", *(f(sum(s[i] * q for i, q in enumerate(map(float, [model.equilibrium()[1]['M'][k] for k in 'xyz'])))) for f in (np.min, np.max)))

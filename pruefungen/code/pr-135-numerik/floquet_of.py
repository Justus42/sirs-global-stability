"""Floquet multipliers of a wave stored by fourier.py or control.py (original rates).  Usage: floquet_of.py FILE.npz [state_out]"""
import subprocess
import sys

import mpmath as mp
import numpy as np

from common import BUILD, field, setup, write_state
from fourier import LD, Pair, digits, states
from model import load

mp.mp.dps = 30
P, params = setup()
n, sc = P[0], P[-1]
pair = Pair(*load())
d = np.load(sys.argv[1])
T, N = d["T"], len(d["a"])
k = np.arange(N // 2 + 1).astype(LD)
X = np.zeros((n, 6), LD)
for c, f in enumerate(states(pair, d["a"], d["b"], T)):
    g = np.fft.rfft(f) / N
    g[1:] *= 2
    X[:, c] = (np.exp(-2j * LD(mp.nstr(mp.pi, 30)) * np.outer(np.arange(n).astype(LD) / n, k)) @ g).real
name = sys.argv[1].split("/")[-1][:-4]
st = sys.argv[2] if len(sys.argv) > 2 else f"{BUILD}/{name}_state.txt"
write_state(st, [mp.mpf(np.format_float_scientific(v, precision=20, unique=False)) for v in X.ravel()])
tau = mp.mpf(digits(T)) / n
out = f"{BUILD}/{name}_flow.txt"
subprocess.run([f"{BUILD}/flow", "quad", params, st, mp.nstr(tau, 25), "250", "30", out], check=True)
Y = [mp.mpf(s) for s in open(out)]
X0 = [mp.mpf(s) for s in open(st)]
print(f"{name}: period {digits(T)}, y_M/y* {float(X[:, 1].min()):.6f} .. {float(X[:, 1].max()):.6f}, smallest component "
      f"{float(X.min()):.4f}, shift residual {mp.nstr(max(abs(Y[i] - X0[i - 6]) for i in range(6 * n)), 3)}")
subprocess.run([f"{BUILD}/flow", "jac", params, st, mp.nstr(tau, 20), "500", "16", f"{BUILD}/{name}.bin", "50"],
               check=True, stdout=subprocess.DEVNULL)
J = np.fromfile(f"{BUILD}/{name}.bin").reshape(6 * n, 6 * n)
ev = np.linalg.eigvals(np.roll(J, -6, axis=0))
ev = ev[np.argsort(-abs(ev))]
w = ev**n
print("   largest multipliers over one period:", *(f"{v.real:+.5f}{v.imag:+.5f}i (|mu| {abs(v):.6f})" for v in w[:5]))
print("   multipliers with |mu| > 1 + 1e-6:", int((abs(w) > 1 + 1e-6).sum()))

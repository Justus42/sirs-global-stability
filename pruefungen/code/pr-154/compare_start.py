"""Start values of the pull request against the independently found wave (after the search was finished). usage: compare_start.py start_n300.txt wave.npy"""
import sys, numpy as np, model
from to_ring import *
from scipy.optimize import minimize_scalar
X = np.loadtxt(open(sys.argv[1]).read().split("\n")[3:]); e = model.equilibrium()[1]
s = X / np.array([float(e[c][k]) for c in "MC" for k in "xyz"]); W0 = np.load(sys.argv[2]); N = (len(W0) - 1) // 2
c = np.fft.fft(Wave(N, pars()).state(W0), axis=1) / N; k = np.fft.fftfreq(N, 1 / N); q = abs(k) < 1200; c, k = c[:, q], k[q]
E = np.exp(-2j * np.pi * np.outer(k, np.arange(300)) / 300); at = lambda a: ((c * np.exp(2j * np.pi * k * a)) @ E).real.T
f = lambda a: ((at(a) - s)[:, 1:] ** 2).sum(); g = np.linspace(0, 1, 301); a = g[np.argmin([f(x) for x in g])]
o = minimize_scalar(f, bracket=(a - .003, a, a + .003), tol=1e-10)
print("phase", o.x, " largest difference relative to equilibrium: without p of M", abs(at(o.x) - s)[:, 1:].max(), " all 1800 values", abs(at(o.x) - s).max())

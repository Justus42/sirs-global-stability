"""Distance of simulated states to the wave (method 1, 4096 points), minimised over the time shift. usage: distance.py wave.npy snap [every]"""
import sys, numpy as np
from scipy.optimize import minimize_scalar
from fourier import *
X = np.load(sys.argv[1]); N = (len(X) - 1) // 2; st = Wave(N, pars()).state(X); T = X[-1]
c = np.fft.fft(st, axis=1) / N; k = np.fft.fftfreq(N, 1 / N); q = abs(k) < 1200; c, k = c[:, q], k[q]; ex = np.exp(-2j * np.pi * np.outer(k, np.arange(n)) / n)
at = lambda s: ((c * np.exp(2j * np.pi * k * s)) @ ex).real.T              # state of the ring at phase s
grid = (c @ np.exp(2j * np.pi * np.outer(k, np.arange(600)) / 600)).real.T
idx = (np.arange(600)[:, None] - 2 * np.arange(n)) % 600                    # phase g/600, pair i -> grid point g - 2i
d = np.fromfile(sys.argv[2]).reshape(-1, 1 + 6 * n); ev = int(sys.argv[3]) if len(sys.argv) > 3 else 1; last = None
print("# t   phase   max distance over v,u of M and p,v,u of C   distance in all 1800 values   factor per output")
for r in d[::ev]:
    if abs(r[1:] - 1).max() < .05: print(f"{r[0]:.4f}  within 0.05 of the equilibrium"); last = None; continue
    p, v, u = r[1:].reshape(3, 2 * n); s = np.stack([p[::2], v[::2], u[::2], p[1::2], v[1::2], u[1::2]], 1)
    f = lambda a: ((at(a)[:, 1:] - s[:, 1:]) ** 2).sum()
    a = ((grid[idx][:, :, 1:] - s[None, :, 1:]) ** 2).sum((1, 2)).argmin() / 600
    o = minimize_scalar(f, bracket=(a - 1 / 600, a, a + 1 / 600), tol=1e-9); a = o.x
    e = at(a) - s; m = abs(e[:, 1:]).max()
    print(f"{r[0]:.4f}  {a % 1:.8f}  {m:.4e}  {abs(e).max():.3e}  {(m / last[1]) if last else float('nan'):.4f}", flush=True); last = (a, m)

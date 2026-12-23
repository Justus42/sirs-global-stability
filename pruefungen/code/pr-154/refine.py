"""Refine a coarse candidate: N -> larger N with damped Newton. usage refine.py cand.npy N1 N2 ... out.npy"""
import sys, numpy as np
from fourier import *
X = np.load(sys.argv[1]); P = pars()
for N in map(int, sys.argv[2:-1]):
    W = Wave(N, P); X, r, ok = W.newton(resample(X, N), it=60); s = W.state(X)
    sp = np.abs(np.fft.fft(X[:N])) / N
    print(sys.argv[1].split("/")[-1], f"N={N} ok={ok} T={X[-1]:.15f} res={r:.1e} vC {s[4].min():.9f}..{s[4].max():.9f} vM {s[1].min():.9f}..{s[1].max():.9f} min {s.min():.4e} spectrum tail {sp[N//2-N//32:N//2].max():.1e}", flush=True)
    if not ok: break
    np.save(sys.argv[-1], X)

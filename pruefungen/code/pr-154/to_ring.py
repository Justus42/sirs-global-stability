"""Wave on the grid -> start of the full ring: pair j at time 0 is pair 0 at time -jT/n. usage to_ring.py wave.npy out.txt"""
import sys, numpy as np
from fourier import *
def ring(X, P, n=n):
    N = (len(X) - 1) // 2; s = Wave(N, P).state(X); c = np.fft.fft(s, axis=1) / N; k = np.fft.fftfreq(N, 1 / N)
    return (c @ np.exp(-2j * np.pi * np.outer(k, np.arange(n)) / n)).real.T
if __name__ == "__main__":
    X = np.load(sys.argv[1]); Y = np.maximum(ring(X, pars()), 1e-4)
    np.savetxt(sys.argv[2], Y, fmt="%.17g"); print(sys.argv[1], X[-1], Y.min())

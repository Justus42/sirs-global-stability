"""Compare the two solutions of the wave (shoot.py in __float128, fourier.py in long double) value by value."""
import sys

import mpmath as mp
import numpy as np

from common import BUILD, read_state, scales
from fourier import LD, Pair, states
from model import load

mp.mp.dps = 40
pair = Pair(*load())
n = pair.n
X = read_state(f"{BUILD}/wave_start.txt")
tau = mp.mpf(open(f"{BUILD}/wave_start_tau.txt").read())
W = np.array([LD(mp.nstr(v, 25)) for v in X]).reshape(n, 6)
for name in sys.argv[1:]:
    d = np.load(f"{BUILD}/fourier_{name}.npz")
    N = len(d["a"])
    st = states(pair, d["a"], d["b"], d["T"])
    k = np.arange(N // 2 + 1).astype(LD)
    w = 2 * LD(mp.nstr(mp.pi, 30))
    F = [np.fft.rfft(f) / N for f in st]

    def at(f, s):  # values at times (s - j/n) periods
        t = s - np.arange(n).astype(LD) / n
        m = min(len(f), 3000)
        E = np.exp(1j * w * np.outer(t, k[:m]))
        c = f[:m] * 2
        c[0] /= 2
        return (E @ c).real, (E @ (c * 1j * w * k[:m])).real

    trial = np.arange(200) / 200
    s = LD(trial[np.argmin([float(abs(at(F[4], LD(q))[0] - W[:, 4]).max()) for q in trial])])
    for _ in range(20):  # one common time shift, least squares on y_C
        v, dv = at(F[4], s)
        s += (dv @ (W[:, 4] - v)) / (dv @ dv)
    diff = [float(abs(at(F[c], s)[0] - W[:, c]).max()) for c in range(6)]
    print(f"{name}: shift {float(s):+.3e}, period difference {float(abs(d['T'] - LD(mp.nstr(n * tau, 25)))):.1e}, "
          "largest differences x_M y_M z_M x_C y_C z_C:", *(f"{v:.1e}" for v in diff))

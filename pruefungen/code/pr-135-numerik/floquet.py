"""Task 3: stability of the wave, checked twice.

1. Eigenvectors of the rotated derivative matrix from shoot.py (monodromy.npy).
2. The unstable pair is verified with the other time integrator: both SDIRK runs from wave +- d*vector over one
   period, the difference quotient is compared with multiplier*vector.
"""
import subprocess

import mpmath as mp
import numpy as np

from common import BUILD, read_state, setup, write_state

mp.mp.dps = 30
P, params = setup()
n = P[0]
J = np.load(f"{BUILD}/monodromy.npy")
ev, vec = np.linalg.eig(np.roll(J, -6, axis=0))
order = np.argsort(-abs(ev))
X = np.array([float(v) for v in read_state(f"{BUILD}/wave_start.txt")])


def push(v, d=1e-5):
    out = []
    jobs = []
    for s in (1, -1):
        a, b = f"{BUILD}/fl_{s}.txt", f"{BUILD}/fl_out_{s}.txt"
        write_state(a, [mp.mpf(float(x)) for x in X + s * d * v])
        jobs.append((subprocess.Popen([f"{BUILD}/sim", "sdirk", params, a, "40000", "1", b, "1"],
                                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL), b))
    for job, b in jobs:
        assert job.wait() == 0
        out.append(np.array([float(v) for v in read_state(b)]))
    return (out[0] - out[1]) / (2 * d)


for q in (order[0], order[3]):
    w = vec[:, q] / abs(vec[:, q]).max()
    mu = ev[q] ** n
    got = push(w.real)
    want = (mu * w).real
    print(f"multiplier {mu:.8f}, |mu| {abs(mu):.8f}: largest entry of (flow difference - prediction) "
          f"{abs(got - want).max():.1e} (prediction has size {abs(want).max():.2f})")
    amp = abs(w.reshape(n, 6)).max(1)
    print("   size of the vector along the ring, every 40th pair:", np.round(amp[::40], 4))
    f = abs(np.fft.fft(w.reshape(n, 6)[:, 1] / X.reshape(n, 6)[:, 1]))
    print("   strongest ring modes of the relative change of y_M:", np.argsort(-f)[:4])

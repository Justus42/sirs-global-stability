"""Follow the wave of the earlier 400-pair example (Pull Request 135, recomputed in pr-138) to the rates of
Pull Request 154: logarithms of all rates and the number of pairs (as time shift T/n) move linearly.
The start values of Pull Request 154 are not used.  usage: homotopy.py wave_quad.txt N out.npy NMAX [resume.npz]"""
import sys, json, time, numpy as np
from fourier import *
from mpmath import mpf, log, exp
OLD = json.load(open("input/rates_n400.txt"))
KEYS = model.KEYS
m0 = [mpf(OLD["M"][k]) for k in KEYS[:5]] + [mpf(OLD["W_M_from_C"])]
c0 = [mpf(OLD["C"][k]) for k in KEYS[:5]] + [mpf(OLD["W_C_from_M"])]
def at(s):
    f = lambda a, b: dict(zip(KEYS, (exp((1 - s) * log(x) + s * log(b[k])) for x, k in zip(a, KEYS))))
    if s >= 1: return pars(model.M, model.C), 300.0
    return pars(f(m0, model.M), f(c0, model.C)), float(1 / ((1 - s) / 400 + s / 300))
q = np.loadtxt(sys.argv[1]); N = int(sys.argv[2]); NMAX = int(sys.argv[4])
P, n0 = at(0)
# J_M = p_M * v_C(previous pair)
JM = q[:, 0] * np.roll(q[:, 4], 1); JC = q[:, 3] * q[:, 1]
from scipy.signal import resample as rs
rev = lambda J: rs(np.roll(J[::-1], 1), N)      # pair j <-> time -j/n
X = np.concatenate([rev(JM), rev(JC), [1.0]])
s = 0.0
if len(sys.argv) > 5:                           # resume from a saved file
    z = np.load(sys.argv[5]); X, s = z["X"], float(z["s"]); P, n0 = at(s); N = (len(X) - 1) // 2
W = Wave(N, P, n0); X, r, ok = W.newton(X, it=30); print("start", ok, r, X[-1], np.ptp(X[:N]), flush=True)
h, old = 0.02 if s == 0 else 0.12, None; t0 = time.time()
tail = lambda X: np.abs(np.fft.fft(X[:N])[N // 2 - N // 16:N // 2]).max() / N
while s < 1 and ok:
    s1 = min(1, s + h); P1, n1 = at(s1); W = Wave(N, P1, n1)
    G = X if old is None else X + (X - old[1]) * (s1 - s) / (s - old[0])
    Y, r, ok1 = W.newton(G, it=12)
    if ok1 and np.ptp(Y[:N]) > .1:
        old = (s, X); s, X = s1, Y; h = min(h * 1.5, .2); st = W.state(X)
        print(f"s={s:.5f} T={X[-1]:.9f} vC {st[4].min():.6f}..{st[4].max():.6f} min {st.min():.4f} res {r:.0e} {time.time()-t0:.0f}s", flush=True)
        np.savez(sys.argv[3], X=X, s=s)
        if tail(X) > 1e-7 and N < NMAX:           # refine the grid when the front is no longer resolved
            N *= 2; X = resample(X, N); old = None; h = min(h, .03)
            W = Wave(N, P1, n1); X, r, ok = W.newton(X, it=12); print("grid", N, ok, X[-1], f"tail {tail(X):.0e}", flush=True)
    else:
        h /= 2.5
        if h < 1e-5: print("stuck at", s); break

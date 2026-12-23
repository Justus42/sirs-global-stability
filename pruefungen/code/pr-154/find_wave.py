"""Random dips as start of the Newton method (seed = argument). Prints every non-constant wave found."""
import sys, numpy as np
from fourier import *
seed = int(sys.argv[1]); trials = int(sys.argv[2]); N = int(sys.argv[3]) if len(sys.argv) > 3 else 256
rng = np.random.default_rng(seed); W = Wave(N, pars()); s = np.arange(N) / N; seen = []
for q in range(trials):
    dep, wl, wr = rng.uniform(1, 7), *np.exp(rng.uniform(np.log(.01), np.log(.4), 2)); T = np.exp(rng.uniform(np.log(.4), np.log(3)))
    x = (s + .5) % 1 - .5
    ph = np.exp(-dep / (np.exp(-x / wl) + np.exp(x / wr)) * 2); ph /= ph.mean()
    JM, vM = driven(W.P[0], ph, T); JC, vC = driven(W.P[1], vM, T)
    X, r, ok = W.newton(np.concatenate([JM, JC, [T]]), it=40)
    if r < 1e-9 and np.ptp(X[:N]) > 1e-3:
        st = W.state(X); mn = st.min()
        key = (round(X[-1], 4), round(st[4].max(), 3))
        if key not in seen:
            seen.append(key); print(f"seed {seed} trial {q} (depth {dep:.2f} widths {wl:.3f} {wr:.3f} T0 {T:.3f}): T={X[-1]:.9f} vC {st[4].min():.5f}..{st[4].max():.5f} vM {st[1].min():.5f}..{st[1].max():.5f} min {mn:.2e} res {r:.1e}", flush=True)
            np.save(f"/tmp/w/cand_{seed}_{q}.npy", X)
print("seed", seed, "done", trials)

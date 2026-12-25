"""Example for the assumption of Satz 4: independence of (S, S I, I, 1) over the first four years after introduction."""
import numpy as np
from exact import N, simulate

if __name__ == "__main__":
    p = dict(R0=2.0, g=365 / 7, a=0.1, d=1.0)
    out = []
    for h in (1, 2):  # second run with a perturbed start as a check that the values are not solver noise
        t, S, I = simulate(p, (0.999, 1e-3 * (1 + (h - 1) * 1e-9)), 4)
        sv = []
        for j in range(N):
            s, i = S[j::N][:4], I[j::N][:4] / I.mean()
            m = np.c_[s, s * i, i, np.ones(4)]
            sv.append(np.linalg.svd(m / np.linalg.norm(m, axis=0), compute_uv=False)[-1])
        out.append(np.array(sv))
    k = int(out[0].argmax())
    print(f"after introduction, 4 years: smallest singular value (columns normalised) at best season {out[0][k]:.2e} (t={k/N:.3f}), "
          f"median over seasons {np.median(out[0]):.1e}; change under a 1e-9 perturbation {abs(out[0]-out[1])[k]:.0e}")

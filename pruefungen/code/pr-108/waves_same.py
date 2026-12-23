"""Hint only.  Own search for waves when both groups share d, gamma, xi (life 70 years), only at high fatality:
the wide search in thresholds.py finds nothing there, because the region is tiny.  Same evaluator `ev`,
but log-odds scale for the fatality, a low Phi and R_1 range, and a restart from the best point with shrinking boxes."""
import sys
import numpy as np
from concurrent.futures import ProcessPoolExecutor
import thresholds as T


def build(z, dur, imm, mode):
    lin = lambda k, lo, hi: lo + (hi - lo) * z[:, k]
    lg = lambda k, lo, hi: np.exp(lin(k, np.log(lo), np.log(hi)))
    fat = np.stack([1 / (1 + np.exp(-lin(0, -6, 7))), 1 / (1 + np.exp(-lin(1, 1, 7)))], 1)
    d = np.full(fat.shape, 1 / 70); g = np.full(fat.shape, 365.25 / dur); x = np.full(fat.shape, 1 / imm)
    r = (g + d) / (1 - fat)
    R = np.stack([lg(2, 1, 20), lg(3, .05, 1)], 1)
    return fat * r, d, g, x, r, R, lg(4, 1e-7, 1)[:, None], np.ones(len(z), bool)


T.build = build


def search(job):
    dur, imm, seed = job
    rng = np.random.default_rng(seed)
    z = rng.random((30000, 5)); f = T.ev(z, dur, imm, "same", "waves")
    k = np.argsort(f)[:200]; z, f = z[k], f[k]; s = np.full(200, .1)
    for _ in range(900):                                             # 200 independent (1+1) searches
        y = np.clip(z + s[:, None] * rng.normal(size=z.shape) * (rng.random(z.shape) < .5), 0, 1)
        h = T.ev(y, dur, imm, "same", "waves"); u = h < f
        z[u], f[u] = y[u], h[u]; s = np.clip(np.where(u, s * 1.6, s * .88), 1e-5, .3)
    k = f.argmin()
    return f[k], z[k], (f < 9).sum()


if __name__ == "__main__":
    jobs = [(dur, imm, s) for dur in (7, 30, 365) for imm in (.5, 2, 10, 50) for s in (0, 1, 2)]
    with ProcessPoolExecutor(int(sys.argv[1])) as ex: res = list(ex.map(search, jobs))
    for i in range(0, len(jobs), 3):
        dur, imm, _ = jobs[i]
        print(f"waves {dur} d, same, immunity {imm} y:", [f"{np.exp(f):.2%} ({n}/200)" if f < 9 else "none" for f, _, n in res[i:i+3]])
        f, z, _ = min(res[i:i+3], key=lambda t: t[0])
        if f < 9:
            a, d, g, x, r, R, ph, ok = build(z[None], dur, imm, "same")
            print("     best: fatality", (a / r)[0].round(5), "R", R[0].round(4), "Phi", f"{ph[0, 0]:.4g}", "R0 - 1 =", f"{T.r0m1(R, a, d, g, x, ph):.3g}")

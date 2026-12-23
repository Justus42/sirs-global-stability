"""Hints only.  Own search (differential evolution, two groups) for the smallest fatality a/r that
allows several equilibria or an unstable equilibrium with R0 > 1, under the ranges stated in section 6."""
import sys, numpy as np
from concurrent.futures import ProcessPoolExecutor
R0MIN = float(__import__("os").environ.get("R0MIN", "1"))
FIX = "gamma"      # infectious period = 1/gamma (as the author's program has it) or 1/r (deaths included)
def build(z, dur, imm, mode):
    s = lambda k, lo, hi: np.exp(np.log(lo)+(np.log(hi)-np.log(lo))*z[:, k])
    st = lambda f, i, j: np.stack([f(i), f(j)], 1)
    fat = st(lambda k: s(k, 1e-4, .999), 0, 1)
    if mode == "same": d = np.full(fat.shape, 1/70); r = np.full(fat.shape, 365.25/dur); x = np.full(fat.shape, 1/imm)
    else: d = 1/st(lambda k: s(k, 20, 80), 2, 3); r = 365.25/dur*st(lambda k: s(k, 1/3, 3), 4, 5); x = 1/imm*st(lambda k: s(k, 1/3, 3), 6, 7)
    if FIX == "gamma": g = r; r = (g+d)/(1-fat); a = fat*r
    else: a = fat*r; g = r-d-a
    R = np.stack([s(8, 1, 20), s(9, .05, 1)], 1); ph = s(10, 1e-7, 1)[:, None]
    return a, d, g, x, r, R, ph, g.min(1) > 0
def ev(z, dur, imm, mode, what):
    a, d, g, x, r, R, ph, ok = build(z, dur, imm, mode); g = np.maximum(g, 1e-9); q = g/(d+x); al = a/d; c = 1+al+q
    u = R*(1+al*ph)/(1+c*R*ph)-1; ok = ok & (u[:, 0]*u[:, 1] < 0); m = 1/np.maximum(abs(u), 1e-300); m = m/m.sum(1)[:, None]   # sizes that make ph an equilibrium
    fat = (a/r).max(1); In = R*ph/(1+c*R*ph)
    if what == "several":
        viol = -(m*In*(al-c*R)/(1+c*R*ph)).sum(1)/(m*In*c*R/(1+c*R*ph)).sum(1)      # H' >= 0 at a zero, so there is another zero
    else:
        ok &= (m*R).sum(1) > R0MIN
        N = np.ones_like(In)-al*In; S = 1-c*In; M = (m*N).sum(1)[:, None]; lam = R*r*ph; n = 2; J = np.zeros((len(z), 6, 6)); rg = [0, 1]
        dI = m*(1-ph)/M; dSR = -m*ph/M                                            # d Phi / dI_j , d Phi / dS_j ; m/N0 cancels in relative units
        for i in rg:
            J[:, i, i] = -lam[:, i]-d[:, i]; J[:, i, 4+i] = x[:, i]; J[:, 2+i, i] = lam[:, i]; J[:, 2+i, 2+i] = -r[:, i]; J[:, 4+i, 2+i] = g[:, i]; J[:, 4+i, 4+i] = -d[:, i]-x[:, i]
            w = R[:, i]*r[:, i]*S[:, i]
            for j in rg:
                for off, D in ((0, dSR), (2, dI), (4, dSR)): J[:, i, off+j] -= w*D[:, j]; J[:, 2+i, off+j] += w*D[:, j]
        J[~np.isfinite(J)] = -1e9; L = np.linalg.eigvals(J); osc = abs(L.imag) > 1e-9*abs(L)
        viol = -np.where(osc, L.real/abs(L.imag+1e-300), -1e3).max(1)      # damping ratio of the least damped oscillation
    f = np.where(viol <= 0, np.log(fat), 10+np.minimum(np.log1p(np.maximum(viol, 0)), 50)); return np.where(ok & np.isfinite(f), f, 1e3)
def r0m1(R, a, d, g, x, ph):
    al = a/d; c = 1+al+g/(d+x); u = (R*(1+al*ph)/(1+c*R*ph)-1)[0]; return (1/abs(u)*(R[0]-1)).sum()/(1/abs(u)).sum()
def search(job):
    dur, imm, mode, what, seed, pop, gens = job; rng = np.random.default_rng(seed); Z = rng.random((pop, 11)); f = ev(Z, dur, imm, mode, what)
    for it in range(gens):
        i, j, k = rng.integers(0, pop, (3, pop)); top = np.argsort(f)[:max(5, pop//12)]; b = Z[rng.choice(top, pop)]; F = rng.uniform(.3, .9, (pop, 1))
        T = np.where(rng.random(Z.shape) < rng.choice([.3, .9], (pop, 1)), Z+F*(b-Z)+F*(Z[j]-Z[k]), Z); T = abs(T); T = np.where(T > 1, 2-T, T); T = np.clip(T, 0, 1)
        ft = ev(T, dur, imm, mode, what); u = ft <= f; Z[u], f[u] = T[u], ft[u]
    k = f.argmin(); return f[k], Z[k]
if __name__ == "__main__":
    what = sys.argv[1]; FIX = sys.argv[4]; durs = [int(v) for v in sys.argv[2].split(",")]; jobs = []; seeds = 4
    pop, gens = (400, 400) if what == "several" else (400, 700)
    for dur in durs:
        for mode in (("differ",) if R0MIN > 1 else ("same", "differ")):
            for imm in (.5, 2, 10, 50): jobs += [(dur, imm, mode, what, s, pop, gens) for s in range(seeds)]
    with ProcessPoolExecutor(int(sys.argv[3])) as ex: res = list(ex.map(search, jobs))
    for k in range(0, len(jobs), seeds):
        v = [f"{np.exp(f):.2%}" if f < 9 else "none" for f, _ in res[k:k+seeds]]; f, z = min(res[k:k+seeds], key=lambda t: t[0]); dur, imm, mode = jobs[k][:3]
        print(f"{what} {dur} d, {mode}, immunity {imm} y: {v}", flush=True)
        if f < 9:
            a, d, g, x, r, R, ph, ok = build(z[None], dur, imm, mode); print("     best: life", (1/d[0]).round(1), "1/gamma days", (365.25/g[0]).round(1), "immune years", (1/x[0]).round(2), "fatality", (a/r)[0].round(5), "R", R[0].round(3), "Phi", f"{ph[0,0]:.4g}", "R0 - 1 =", f"{r0m1(R, a, d, g, x, ph):.3g}")

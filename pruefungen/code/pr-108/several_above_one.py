"""Two groups: several endemic equilibria need R0 <= 1 (exact).  Three groups: hint for the smallest fatality a/r
with several equilibria at R0 > 1.  Ranges as in section 6 (R_j in [0.05, 20], life 20 to 80 y, factor 3 around the values).

H(P) = sum m_j u_j(P), u_j = R_j(1+a_j P)/(1+c_j R_j P) - 1, H(0) = R0 - 1 (sum m = 1), H(1) < 0.
At most n roots.  If H(P0) = 0, H'(P0) > 0 and H(0) > 0 there is another root on each side of P0."""
import sys
import numpy as np
import sympy as sp
from concurrent.futures import ProcessPoolExecutor
np.seterr(all="ignore")
LEAST = 1e-3                                                          # R0 - 1 at least this


def symbolic():
    P = sp.symbols("P"); s = sp.symbols("R1 R2 a1 a2 q1 q2 m1 m2", positive=True); R1, R2, a1, a2, q1, q2, m1, m2 = s
    t = lambda m, R, a, q: (m * (R * (1 + a * P) - (1 + (1 + a + q) * R * P)), 1 + (1 + a + q) * R * P)
    A, B = t(m1, R1, a1, q1), t(m2, R2, a2, q2); n = sp.Poly(sp.expand(A[0] * B[1] + B[0] * A[1]), P)
    neg = all(c < 0 for c in sp.Poly(n.eval(1), *s).coeffs())
    print("two groups: numerator of H has degree", n.degree(), "in Phi, value at 0:", sp.factor(n.eval(0)), "; all terms at 1 negative:", neg)
    print("  so for R0 > 1 exactly one root in (0, 1)")


def build(z, dur, imm, mode):
    lg = lambda k, lo, hi: np.exp(np.log(lo) + np.log(hi / lo) * z[:, k:k+3])
    top = 1 / (1 + np.exp(-(-7 + 14 * z[:, 0:1])))                     # the largest fatality; the groups are interchangeable
    fat = top * np.concatenate([np.ones_like(top), np.minimum(1, np.exp(1 - 6 * z[:, 1:3]))], 1)
    if mode == "same": d, g, x = np.full(fat.shape, 1 / 70), np.full(fat.shape, 365.25 / dur), np.full(fat.shape, 1 / imm)
    else: d, g, x = 1 / lg(3, 20, 80), 365.25 / dur * lg(6, 1/3, 3), 1 / imm * lg(9, 1/3, 3)
    a = fat / (1 - fat) * (g + d) / d
    return fat, d, g, x, a, 1 + a + g / (d + x), lg(12, .05, 20), np.exp(np.log(1e-7) * (1 - z[:, 15:16]))


def ev(z, *arg):
    fat, d, g, x, a, c, R, P = build(z, *arg)
    u = R * (1 + a * P) / (1 + c * R * P) - 1; du = P * R * (a - c * R) / (1 + c * R * P) ** 2; h0 = R - 1 - LEAST
    lam = np.linspace(0, 1, 21)[:, None]; best = np.full(len(z), -9.); M = np.zeros_like(u)
    V = []                                                            # vertices of {m in simplex, m.u = 0}: two groups each
    for i, j in ((0, 1), (0, 2), (1, 2)):
        m = np.zeros_like(u); s = u[:, i] - u[:, j]; m[:, i] = -u[:, j] / s; m[:, j] = u[:, i] / s; V.append((m, u[:, i] * u[:, j] < 0))
    for p, q in ((0, 1), (0, 2), (1, 2)):
        for l in lam:
            m = l * V[p][0] + (1 - l) * V[q][0]
            s1 = (m * du).sum(1) / (m * abs(du)).sum(1); s2 = (m * h0).sum(1) / (m * abs(h0)).sum(1); v = np.where(V[p][1] & V[q][1], np.minimum(s1, s2), -9)
            b = v > best; best[b] = v[b]; M[b] = m[b]
    f = np.where(best > 1e-3, np.log(fat.max(1)), 10 - best)
    return np.where(np.isfinite(f), f, 99), M


def search(job, start=None):
    *arg, seed = job; rng = np.random.default_rng(seed)
    z = rng.random((4000, 16)) if start is None else np.clip(start + .1 * rng.normal(size=(4000, 16)) * (rng.random((4000, 16)) < .3), 0, 1)
    if start is not None: z[0] = start
    f = ev(z, *arg)[0]; k = np.argsort(f)[:80]; z, f = z[k], f[k]; s = np.full(80, .1)
    for _ in range(2500):
        y = np.clip(z + s[:, None] * rng.normal(size=z.shape) * (rng.random(z.shape) < rng.choice([.1, .3, .7], (len(z), 1))), 0, 1); h = ev(y, *arg)[0]; w = h < f
        z[w], f[w] = y[w], h[w]; s = np.clip(np.where(w, s * 1.5, s * .92), 1e-5, .3)
    k = f.argmin(); return f[k], z[k]


if __name__ == "__main__":
    symbolic()
    jobs = [(30, imm, mode, s) for mode in ("same", "differ") for imm in (.5, 2, 10, 50) for s in range(4)]
    with ProcessPoolExecutor(int(sys.argv[1])) as ex: 
        res = list(ex.map(search, jobs))
        for _ in range(3):                                            # follow the best point of each case, four new searches around it
            best = [min(res[i - i % 4:i - i % 4 + 4], key=lambda t: t[0])[1] for i in range(len(jobs))]
            first = [f"{np.exp(v):.2%}" if v < 9 else "none" for v, _ in res] if _ == 0 else first
            res = list(ex.map(search, jobs, best))
    for i in range(0, len(jobs), 4):
        f, z = min(res[i:i+4], key=lambda t: t[0]); dur, imm, mode, _ = jobs[i]
        print(f"three groups, R0 > 1, 1/gamma {dur} d, {mode}, immunity {imm} y:", [f"{np.exp(v):.2%}" if v < 9 else "none" for v, _ in res[i:i+4]], "first round", first[i:i+4])
        if f < 9:
            fat, d, g, x, a, c, R, P = (v[0] for v in build(z[None], dur, imm, mode)); m = ev(z[None], dur, imm, mode)[1][0]
            H = lambda p: (m * (R * (1 + a * p[:, None]) / (1 + c * R * p[:, None]) - 1)).sum(1)
            t = np.concatenate([np.exp(np.linspace(np.log(1e-12), 0, 400001))]); h = H(t); print("     fatality", fat.round(4), "R", R.round(3), "m", m.round(5), "R0", round(float((m * R).sum()), 5), "sign changes of H in (0,1):", int((h[1:] * h[:-1] < 0).sum()))

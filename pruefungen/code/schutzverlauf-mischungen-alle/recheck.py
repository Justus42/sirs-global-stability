"""Own check of schutzverlauf-mischungen-alle/SATZ.md, written from the text without the author's program.
Part 1  exact (sympy): the identities behind the lemma (4), (5), the balance (6), and the kernel formula for (3)
Part 2  floating point, hint only: periodic courses made of pulses. Infections J are point masses m_j at times t_j; while a pulse
        acts S falls from S- to S+, so the integral of J/S over it is ln(S-/S+). Between pulses y, r, Z are sums of exponentials.
        Checks (a), (b), (2), (3), (4), (6) and searches for a violation of (*)."""
import numpy as np, sympy as sp
from scipy.optimize import minimize

def part1():
    print('Part 1')
    S, y, r, th, t, tau, l = sp.symbols('S y r theta t tau lambda', positive=True); rho = sp.symbols('rho', positive=True)
    ok = lambda name, e: print('  ok:' if sp.simplify(e) == 0 else '  WRONG:', name)
    ys = (1 - rho) / (1 + th); Zs = th * ys; b = rho + ys; B = S + y; Z = 1 - B
    ok('b = 1 - Z*', b - (1 - Zs))
    ok('product of the two terms of the mean', rho * r * y / (ys * S * B) * ys * y / (b * r) - rho * y**2 / (b * S * B))
    g = 2 * sp.log(t / tau) + t**2 + tau**2 - 2 + 2 * tau * (1 / t - t)
    ok("g'", sp.diff(g, t) - 2 * (1 + t**2) * (t - tau) / t**2); ok('g(tau) = 0', g.subs(t, tau))
    # lower bound of (4) with S = t^2 B, rho = tau^2 b
    BB, bb = sp.symbols('B b', positive=True)
    Sx, rx = t**2 * BB, tau**2 * bb; yx = BB - Sx; yy = bb - rx
    ok('bound of (4) is g', sp.expand_log(sp.log(Sx / rx) + sp.log(bb / BB) - 2 * sp.log(t / tau), force=True)
       + (2 * yx * tau / (t * BB) - yx / BB - yy / bb) - (t**2 + tau**2 - 2 + 2 * tau * (1 / t - t)))
    # balance (6): put in <r/S> = <r>/rho, <r/B> = <y/B>, <Z> = theta <r>
    mr, yB, yr, ZB, lnS = sp.symbols('mr yB yr ZB lnS')
    R = lnS + rho / ys * (mr / rho - yB) + ys / b * yr - yB - ys / b + b / Zs * ZB - th * mr / Zs
    ok('y/(SB) = 1/S - 1/B', y / (S * B) - 1 / S + 1 / B)
    ok('(6)', lnS - R - ys / b * (1 - yr) - b / ys * (yB - ZB / th))
    ok('(6) for theta = 0 (B = b = 1, r = y)', (lnS - (lnS + rho / (1 - rho) * (mr / rho - mr) + (1 - rho) * yr - mr - (1 - rho)) - (1 - rho) * (1 - yr)))
    # (3): 1/Q^ = 1/theta + lambda/Q(0+) + int (1 - e^(-lambda a)) m(da) with m >= 0, three rates, also Q(0+) < 1 and a rate near 0
    for w, c in (((1, 2, 3), (1, 5, 40)), ((1, 1, 1), (1, 300, 7000)), ((5, 1, 90), (1, 2, 10**6))):
        W = sum(w) * 2                                     # half of the mass has D = 0
        c = [sp.Rational(x, 1000) for x in c]; w = [sp.Rational(x, W) for x in w]
        H = sp.together(sum(p / (l + q) for p, q in zip(w, c))); Q0 = sum(w); T0 = sum(p / q for p, q in zip(w, c))
        rest = sp.cancel(1 / H - 1 / T0 - l / Q0)          # = sum_k A_k l/(l + e_k) = int (1-e^(-la)) sum A_k e_k e^(-e_k a) da
        n, d = sp.fraction(rest); roots = sp.Poly(d, l).nroots(n=40); A = [(n / sp.diff(d, l)).subs(l, e) / (e) for e in roots]
        print('  kernel m, rates', c, ': poles', [float(-e) for e in roots], 'weights', [float(a) for a in A],
              '>= 0' if all(a > 0 for a in A) and all(e < 0 for e in roots) and abs(rest.subs(l, 0)) == 0 else 'WRONG')

GX, GW = np.polynomial.legendre.leggauss(12)
def course(w0, w, g, gaps, mass, frac, signed=None):
    """w0: probability of D = 0; w_k, g_k: weights and rates; gaps between pulses; masses; frac: how close S comes to 0."""
    L = gaps.sum(); n = len(gaps); rates = np.r_[1., g]; T = 1 + (w / g).sum()
    # Z_k = P(protected, rate k) kernel: w_k (e^{-g t} - e^{-t})/(1-g); u_k = g_k Z_k / w_k
    start = np.r_[0, np.cumsum(gaps)[:-1]]
    A = np.zeros((n, len(rates)))                          # amplitude of the exponential modes right after pulse i, periodic sum
    for i in range(n):
        d = (start[i] - start) % L
        A[i] = (mass[:, None] * np.exp(-np.outer(d, rates)) / -np.expm1(-rates * L)).sum(0)
    ts, ws, idx = [], [], []
    for i in range(n):
        e = np.r_[0, np.geomspace(1e-7, 1, 30)] * gaps[i]; lo, hi = e[:-1, None], e[1:, None]
        ts.append(((lo + hi) / 2 + (hi - lo) / 2 * GX).ravel()); ws.append(((hi - lo) / 2 * GW).ravel()); idx.append(np.full(ts[-1].size, i))
    t, W, idx = np.concatenate(ts), np.concatenate(ws) / L, np.concatenate(idx)
    E = A[idx] * np.exp(-np.outer(t, rates)); y = E[:, 0]; zk = (E[:, 1:] - E[:, :1]) / (1 - g) * w; Z = zk.sum(1)
    Ap = A; yp = Ap[:, 0]; Zp = ((Ap[:, 1:] - Ap[:, :1]) / (1 - g) * w).sum(1); top = (yp + Zp).max()
    k = frac / top; y, zk, Z, yp, Zp, m = k * y, k * zk, k * Z, k * yp, k * Zp, k * mass
    Sp = 1 - yp - Zp; Sm = Sp + m; S = 1 - y - Z; r = w0 * y + (zk * g).sum(1)
    JS = np.log(Sm / Sp).sum() / L; J = m.sum() / L; rho = J / JS
    M = lambda f: (f * W).sum()
    lnS = M(np.log(S / rho)); return dict(lnS=lnS, var=M(np.log(S / rho)**2), S=S, y=y, r=r, Z=Z, M=M, rho=rho, T=T, J=J)

def parts(c):
    S, y, r, Z, M, rho, T = (c[k] for k in ('S', 'y', 'r', 'Z', 'M', 'rho', 'T')); th = T - 1; ys = (1 - rho) / T; b = rho + ys; B = S + y
    R = np.log(S / rho) + rho * r * y / (ys * S * B) + ys * y / (b * r) - y / B - ys / b + (b / B - 1) * Z / (th * ys)
    two, three = 1 - M(y / r), M(y / B) - M(Z / B) / th
    return dict(a=M(r / S) * rho / M(r) - 1, b=M((r - y) / B) / M(y), J=M(y) / c['J'] - 1, Z=M(Z) / th / M(y) - 1, two=two, three=three / M(y / B), R=R.min(),
                six=(c['lnS'] - M(R) - ys / b * two - b / ys * three) / (1 + abs(M(R)) + b / ys * M(y / B)))

rng = np.random.default_rng(5)
def draw(n, K, control=False):
    p = np.r_[rng.normal(0, 1.5, n), rng.normal(0, 1.5, n), rng.normal(0, 3), rng.normal(1, 3), rng.normal(0, 2, K), rng.normal(0, 4, K), rng.normal(0, 2)]
    return p
def unpack(p, n, K, control=False):
    gaps = np.exp(p[:n] - p[:n].max()); gaps *= np.exp(np.clip(p[2 * n], -6, 8)) / gaps.sum(); mass = np.exp(p[n:2 * n] - p[n:2 * n].max())
    frac = 1 / (1 + np.exp(-np.clip(p[2 * n + 1], -6, 25))); q = p[2 * n + 2:]
    g = np.exp(np.clip(q[K:2 * K], -10, 8)); g = np.where(abs(g - 1) < 1e-3, 1.001, g)
    if control:                                            # D = sum of two exponential times: not a mixture, weights with signs
        g = np.sort(g[:2]); g[1] = max(g[1], 1.01 * g[0]); g = np.where(abs(g - 1) < 1e-3, 1.003, g)
        return 0., np.array([g[1], -g[0]]) / (g[1] - g[0]), g, gaps, mass, frac
    w = np.exp(np.r_[q[:K], q[2 * K]] - max(np.r_[q[:K], q[2 * K]])); w /= w.sum(); return w[-1], w[:-1], g, gaps, mass, frac
def value(p, n, K, control=False):
    c = course(*unpack(p, n, K, control)); v = c['lnS'] / c['var']
    return v if np.isfinite(v) and c['var'] > 1e-7 and c['S'].min() > 1e-13 else 9.

def part2():
    print('Part 2'); np.seterr(all='ignore')
    keys = ('a', 'b', 'J', 'Z', 'six'); worst = dict.fromkeys(keys, 0.); low = dict(two=9., three=9., R=9.); cnt = 0
    while cnt < 1500:
        n, K = rng.integers(1, 5), rng.integers(1, 5); c = course(*unpack(draw(n, K), n, K))
        if not c['S'].min() > 1e-6 or c['J'] < 1e-9: continue
        q = parts(c); cnt += 1
        for k in keys: worst[k] = max(worst[k], abs(q[k]))
        for k in low: low[k] = min(low[k], q[k])
    print('  1500 courses, largest relative errors:', {k: f'{v:.0e}' for k, v in worst.items()}); print('  smallest values of (2), (3), (4):', {k: f'{v:.1e}' for k, v in low.items()})
    def search(n, K, control=False, N=4000, k=12):
        P = [draw(n, K) for _ in range(N)]; V = np.array([value(p, n, K, control) for p in P]); best = V.min()
        for j in np.argsort(V)[:k]:
            best = min(best, minimize(value, P[j], (n, K, control), method='Nelder-Mead', options=dict(maxiter=1500, fatol=1e-9)).fun)
        return best
    for n, K in ((1, 1), (1, 3), (2, 2), (3, 3)): print(f'  search, {n} pulses, {K} rates: smallest <ln(S/rho)>/<ln(S/rho)^2> = {search(n, K):.4f}', flush=True)
    print(f'  control, D sum of two exponential times: {search(1, 2, True):.4f}')
if __name__ == '__main__': part1(); part2()

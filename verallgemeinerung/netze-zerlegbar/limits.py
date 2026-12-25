"""Random networks that are not strongly connected. The limit of every solution is predicted from the set of initially
infected cities alone (Theorem in SATZ.md) and compared with a simulation. y and x are integrated as logarithms."""
import sys, numpy as np
from scipy.integrate import solve_ivp
from scipy.sparse.csgraph import connected_components

def reach(W, S):                                    # cities that S can infect, directly or through others, and S
    S = set(S)
    while True:
        new = {i for i in range(len(W)) if i not in S and any(W[i, j] > 0 for j in S)}
        if not new: return S
        S |= new

def parts(W):
    n, lab = connected_components(W > 0, directed=True, connection='strong')
    return [np.flatnonzero(lab == k) for k in range(n)]

def R0(W, g): return max(abs(np.linalg.eigvals(W / g[:, None])))

def predict(W, g, d, B, rule='theorem'):
    A = reach(W, B); src = set()
    for C in parts(W):
        ok = set(C) <= A if rule != 'only parts infected at the start' else bool(set(C) & set(B))
        if ok and R0(W[np.ix_(C, C)], g[C]) > 1: src |= set(C)
    T = sorted(reach(W, src)) if src else []
    if rule == 'no inflow': T = sorted(src)
    n = len(g); y = np.zeros(n)
    if T:
        y[T] = 1.
        V = W.copy()
        if rule == 'no inflow':
            for C in parts(W): V[np.ix_(C, [j for j in range(n) if j not in C])] = 0
        for _ in range(200000):
            F = V @ y; F[[i for i in range(n) if i not in T]] = 0
            new = F / (g + (1 + g / d) * F)
            if abs(new - y).max() < 1e-14: break
            y = new
    return np.r_[y, g * y / d], len(T)

def simulate(W, g, d, y0, z0, T):
    """State (y, x) up to t = 0.5, then (log y, log x), so that neither can become negative or vanish by rounding."""
    n = len(g); x0 = 1 - y0 - z0; x0[x0 < 1e-14] = 0
    def f(t, u): y, x = u[:n], u[n:]; J = x * (W @ y); return np.r_[J - g * y, d * (1 - x - y) - J]
    s = solve_ivp(f, (0, .5), np.r_[y0, x0], method='DOP853', rtol=1e-10, atol=1e-60, max_step=.1)
    if not s.success: raise RuntimeError(s.message)
    u = s.y[:, -1]; P = np.flatnonzero(u[:n] > 0); q = np.setdiff1d(np.arange(n), P); m = len(P); WP, gP, dP = W[np.ix_(P, P)], g[P], d[P]
    y = np.zeros(n); z = np.zeros(n); z[q] = (1 - u[n + q]) * np.exp(-d[q] * (T - .5))      # q: never infected
    if m:
        def pieces(a): L, X = a[:m], a[m:]; return WP * np.exp(np.minimum(X[:, None] + L[None, :] - L[:, None], 600)), WP * np.exp(L)[None, :], np.exp(L), np.exp(np.maximum(X, -600))
        def F(t, a): e, w, yy, x = pieces(a); return np.r_[e.sum(1) - gP, dP * ((1 - yy) / x - 1) - w.sum(1)]
        def Jc(t, a):
            e, w, yy, x = pieces(a); r = np.diag(e.sum(1)); return np.block([[e - r, r], [-w - np.diag(dP * yy / x), -np.diag(dP * (1 - yy) / x)]])
        s = solve_ivp(F, (.5, T), np.log(np.r_[u[P], u[n + P]]), method='BDF', jac=Jc, rtol=1e-8, atol=1e-9)
        if not s.success: raise RuntimeError(s.message)
        y[P] = np.exp(s.y[:m, -1]); z[P] = 1 - y[P] - np.exp(s.y[m:, -1])
    return np.r_[y, z]

def network(rng):
    k = rng.integers(2, 6); size = rng.integers(1, 4, k); lab = np.repeat(np.arange(k), size); n = len(lab)
    g = np.exp(rng.normal(0, 1, n)); d = np.exp(rng.normal(-2, 1.5, n)); W = np.zeros((n, n))
    for a in range(k):
        C = np.flatnonzero(lab == a); m = len(C)
        if m == 1 and rng.random() < .3: continue   # a city without infection inside
        for t in range(m): W[C[t], C[(t + 1) % m]] = np.exp(rng.normal())
        W[np.ix_(C, C)] += (rng.random((m, m)) < .3) * np.exp(rng.normal(size=(m, m)))
        R = rng.choice([rng.uniform(.2, .85), rng.uniform(1.15, 5)]); W[np.ix_(C, C)] *= R / R0(W[np.ix_(C, C)], g[C])
        for b in range(a):
            if rng.random() < .45:
                i, j = rng.choice(C), rng.choice(np.flatnonzero(lab == b)); W[i, j] = 10 ** rng.uniform(-4, 1)
    p = rng.permutation(n); return W[np.ix_(p, p)], g, d

if __name__ == '__main__':
    N = int(sys.argv[1]); rng = np.random.default_rng(int(sys.argv[2])); worst = 0; bad = 0; runs = 0; seen = {}
    ctrl = {'only parts infected at the start': 0, 'no inflow': 0}; mixed = longer = 0
    for _ in range(N):
        W, g, d = network(rng); n = len(g); ends = set()
        for _ in range(4):
            B = rng.choice(n, rng.integers(1, max(2, n // 2 + 1)), replace=False); q = rng.dirichlet([1] * 3, n)
            y0 = np.zeros(n); y0[B] = q[B, 1] * 10 ** rng.uniform(-6, 0); z0 = np.minimum(q[:, 2], 1 - y0)
            if rng.random() < .2: z0 = 1 - y0       # nobody susceptible at the start
            e, m = predict(W, g, d, B); T0 = 3e2 / min(d.min(), g.min(), 1); u = simulate(W, g, d, y0, z0, T0); D = abs(u - e).max()
            if D > 1e-6: longer += 1; u = simulate(W, g, d, y0, z0, 10 * T0); D = abs(u - e).max()
            runs += 1; worst = max(worst, D); bad += D > 1e-6; ends.add(m); mixed += 0 < m < n
            for r in ctrl: ctrl[r] += abs(u - predict(W, g, d, B, r)[0]).max() > 1e-6
        seen[len(ends)] = seen.get(len(ends), 0) + 1
    print(f"{N} networks, {runs} runs: largest distance to the predicted limit {worst:.1e}, more than 1e-6 in {bad} runs ({longer} runs needed ten times the usual time)")
    print(f"runs with infection in the end in some cities but not in all: {mixed}; networks by number of different limits seen (by size): {dict(sorted(seen.items()))}")
    for r, c in ctrl.items(): print(f"control, wrong rule '{r}': {c} of {runs} runs differ")

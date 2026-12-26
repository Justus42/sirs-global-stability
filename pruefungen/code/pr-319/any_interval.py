"""Attack on the conjecture of PR 319 (SATZ.md, section 7) for ARBITRARY distributions of the interval V, dates not moved
by infection, variant K, limit of short infection.  E(V) k(c) = int G(phi+c) g(phi,c) dphi with g independent of V, so
E(V) khat(z) = E h_z(V),  h_z(v) = int_0^v int_0^{v-c} g(phi,c) dphi e^{-zc} dc  (= v khat for exactly fixed v).
Hence some V has khat(z) = 0 if and only if 0 lies in the convex hull of the curve v -> h_z(v). This test covers all V at once.
Gradual loss: g(phi,c) = <n(phi,.), sigma [u(.,c) - u(0,c)]>, from the exact Markov chain of the clock (step h).
All or nothing: g(phi,c) = s(phi) D(c), D = P(susceptible at c | susceptible at 0) - P(same | protected at 0).
margin = min over omega of  max over directions t of  min over v of  Re(e^{-it} h_z(v)) (omega + 1/tau) / K0,  z = i omega,
K0 = int_0^v g(phi,0) dphi, tau = h_0(v) / K0;
positive scaling of each point does not matter for the criterion. margin <= 0 = counterexample. Usage: any_interval.py runs"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import sys
import numpy as np
np.seterr(all='ignore')
from multiprocessing import Pool


def g_gradual(s, F, h, n):
    """s on 2n clock cells"""
    e = np.exp(-F * s * h); m = len(s)
    U = np.empty((m, n)); u = s.copy()
    for c in range(n):
        U[:, c] = u - u[0]
        u = e * np.append(u[1:], u[-1]) + (1 - e) * u[0]
    N = np.zeros((n, m)); x = np.zeros(m); x[0] = 1; S = np.empty(n)
    for f in range(n):
        N[f] = x; S[f] = x @ s
        y = x * e; x = np.append(x.sum() - y.sum(), y[:-1])
    return (N * s) @ U, S


def g_aon(P, F, h, n):
    """P survival curve on the grid 0, h, ..; per step: loss of protection by age of protection, infection resets it"""
    P = P[:n + 1]; q = 1 - np.exp(-F * h)
    # state: susceptible or protected with age j; p_c = P(susceptible at c | freshly protected at 0), renewal equation
    f = np.append(0, P[:-1] - P[1:])                      # loss in step j
    def susc(start):                                      # start: susceptible (True) or fresh
        s = np.zeros(n); new = np.zeros(n + 1); cur = 1. if start else 0.
        if not start:
            new[0] = 1.
        for c in range(n):
            if c:
                cur = cur * (1 - q) + new[:c][::-1] @ f[1:c + 1]
            s[c] = cur; new[c] += cur * q
        return s
    a, b = susc(True), susc(False)
    return np.outer(b, a - b), b


TH = np.linspace(0, 2 * np.pi, 180, endpoint=False)


def margin(g, h, om, ok=None):
    """(margin, omega) for interval lengths v = h, 2h, .., n h (restricted to ok)"""
    n = len(g); A = np.zeros((n, n)); c = np.arange(n)     # A[v, c] = g(v-c, c)
    for v in range(n):
        A[v, :v + 1] = g[v - c[:v + 1], c[:v + 1]]
    H = np.cumsum(A @ np.exp(-1j * h * np.outer(c, om)), axis=0); H0 = np.cumsum(A.sum(1))
    use = (H0 > 1e-6 * H0.max()) & (c >= 8)
    K0 = np.cumsum(g[:, 0]) * h; use &= K0 > 0             # H * h^2 = h_z(v), H0 * h^2 = h_0(v)
    if ok is not None:
        use &= ok
    if use.sum() < 10:
        return 9., 0.
    R = H[use] * h * h * (om + (K0 / (H0 * h * h))[use][:, None]) / K0[use][:, None]
    st = max(1, len(R) // 200); R = R[::st]
    m = np.stack([(R.real * np.cos(t) + R.imag * np.sin(t)).min(0) for t in TH]).max(0)
    j = np.argmin(m)
    return m[j], om[j]


def draw(r, aon):
    return np.concatenate([r.uniform(-3, 0, 3), r.normal(0, 1.5, 3), r.uniform(-3.9, 0, 3), [r.choice([-1, 1])], [r.uniform(-2, 5.5 if aon else 3)]])


def model(p, n, aon):
    from scipy.special import gammaincc
    h = 1 / n; a = (np.arange(2 * n) + (0 if aon else .5)) * h
    w = np.exp(np.append(p[3:6], 0)); w /= w.sum(); F = np.exp(min(p[10], 5.5))
    cv = np.clip(np.exp(p[6:9]), .02, 1.5)
    X = sum(q * gammaincc(k ** -2, a * k ** -2 / m) for q, m, k in zip(w, np.exp(p[:3]), cv))
    X = X if p[9] > 0 else X / (1 - w[3])                 # p[9] > 0: remainder w[3] unprotected from the start
    return g_aon(X, F, h, n) + (F, X) if aon else g_gradual(1 - X, F, h, n) + (F, 1 - X)


def value(p, n, aon, R0max=10.):
    g, S, F, s = model(p, n, aon)
    if s[:n].max() - s[:n].min() < .1:
        return 9., 0.
    ok = np.cumsum(S) / np.arange(1, n + 1) >= 1 / R0max
    # only intervals v whose own mean susceptibility is at least 1/R0max (sufficient for R0 <= R0max of every mixture)
    return margin(g, 1 / n, np.linspace(1, 45, 90), ok)


def attack(job):
    seed, aon, R0max = job
    r = np.random.default_rng(seed + 1000 * aon); n0 = 160
    x = min((draw(r, aon) for _ in range(12)), key=lambda p: value(p, n0, aon, R0max)[0]); b = value(x, n0, aon, R0max); size = .5
    for _ in range(150):
        y = x + (r.random(11) < .4) * r.normal(0, size, 11); y[9] = x[9]; y[:3] = np.clip(y[:3], -3.5, 1); y[10] = min(y[10], 5.5)
        q = value(y, n0, aon, R0max)
        if q[0] < b[0]:
            x, b = y, q; size = min(1, size * 1.3)
        else:
            size = max(.03, size * .95)
    return b, value(x, 640, aon, R0max), x


if __name__ == "__main__":
    print(__doc__)
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    with Pool(4) as P:
        for aon, lim in ((False, 10.), (True, 1e9)):
            R = sorted(P.map(attack, [(i, aon, lim) for i in range(k)], chunksize=1), key=lambda t: t[1][0])
            print(f"\n{'all or nothing' if aon else 'gradual'}, R0 <= {lim:g}: {k} runs, about {162 * k} cases, margin <= 0 on fine grid: {sum(t[1][0] <= 0 for t in R)}")
            for b, f, x in R[:4]:
                _, S, F, s = model(x, 160, aon)
                print(f"  margin n=160 {b[0]:+.4f}, n=640 {f[0]:+.4f} at omega {f[1]:.2f}, F={F:.3g}, " + ("P" if aon else "sigma") + " at 0, 1/8, .., 1: " + str(np.round(np.interp(np.linspace(0, 1, 9), np.arange(320) / 160, s), 2)))

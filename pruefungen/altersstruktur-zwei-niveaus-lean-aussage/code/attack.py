"""Reviewer's program 2: search for starts inside a claimed region that leave it (floats, no proof).

Full rates of levelRates, including the susceptibility 1e-8 and the death rate. Nodes at ages k*h, one node
step per time step, exact within a step for one frozen level J.
Usage: attack.py low|high eps   or   attack.py random seed
"""
import itertools, sys
import numpy as np
h = .1; N = 700; a = np.arange(N)*h + h/2                       # rates on [k h, (k+1) h]
b = np.where(a < 20, .05, np.where((a > 21) & (a < 22), 400., np.where((a > 24) & (a < 44), .05, 1e-8)))
g = np.where(((a > 20) & (a < 21)) | ((a > 23) & (a < 24)), 8., 0.)
w = np.where((a > 22) & (a < 23), 8., 0.)
x = np.arange(N + 1)*h; W = np.zeros(N + 1)                     # weights of the level: trapezoid rule
W[220:231] += h/40; W[[220, 230]] -= h/80
v = 4/13*(70 - x[440:])/26*h; v[[0, -1]] /= 2; W[440:] += v
G8, W8 = np.exp(-g*h), np.exp(-w*h)

def advance(s, i, r, J):
    e = np.exp(-b*h*J[:, None]); s0, i0, r0 = s[:, :-1], i[:, :-1], r[:, :-1]
    inf = s0*(1 - e); rec = i0*(1 - G8); los = r0*(1 - W8)
    S, I, R = np.zeros_like(s), np.zeros_like(i), np.zeros_like(r); S[:, 0] = 1
    S[:, 1:] = s0 - inf + los; I[:, 1:] = i0 + inf - rec; R[:, 1:] = r0 + rec - los
    return S, I, R
def simulate(x0, years):
    s, i, r = x0; V = [i @ W]
    for _ in range(round(years/h)):
        s, i, r = advance(s, i, r, V[-1]); V.append(i @ W)
    return np.array(V), (s, i, r)
def profile(J):
    st = tuple(np.zeros((1, N + 1)) for _ in range(3))
    for _ in range(N + 1): st = advance(*st, np.array([J]))
    return st
def equilibrium(lo, hi):
    f = lambda J: (profile(J)[1] @ W)[0] - J
    for _ in range(45):
        m = (lo + hi)/2; lo, hi = (m, hi) if f(m) > 0 else (lo, m)
    return lo, profile(lo)

EDGES = [0, 7, 14, 20, 20.5, 21, 21.05, 21.2, 22, 22.3, 23, 23.5, 24, 30, 37, 44, 53, 70.1]
BL = [(x >= p) & (x < q) for p, q in zip(EDGES, EDGES[1:])]
MOVES = list(itertools.permutations(range(3), 2)) + [None]      # move eps from one compartment to another
def start(eq, eps, plans):
    X = np.repeat(np.stack([c[0] for c in eq])[None], len(plans), 0)
    for n, p in enumerate(plans):
        for m, B in zip(p, BL):
            if MOVES[m] is None: continue
            u, z = MOVES[m]; d = np.minimum(eps, X[n, u, B]); X[n, u, B] -= d; X[n, z, B] += d
    return X[:, 0], X[:, 1], X[:, 2]

if __name__ == '__main__' and sys.argv[1] in ('low', 'high'):
    low = sys.argv[1] == 'low'; eps = float(eval(sys.argv[2])); rng = np.random.default_rng(1)
    L, U = (1/50, 1/20) if low else (3, 5)
    J, eq = equilibrium(L, U)
    worst = {}
    for goal in (('up', 'down') if low else ('down',)):
        sg = 1 if goal == 'up' else -1
        score = lambda V: (sg*V).max(0)
        plans = rng.integers(0, 7, (60, len(BL))); val = score(simulate(start(eq, eps, plans), 72)[0])
        p, best = plans[val.argmax()], val.max()
        for _ in range(8):                                      # change one or, at random, two blocks
            c = [np.r_[p[:k], m, p[k+1:]] for k in range(len(BL)) for m in range(7) if m != p[k]]
            for _ in range(20):
                q = p.copy(); q[rng.integers(0, len(BL), 2)] = rng.integers(0, 7, 2); c.append(q)
            val = score(simulate(start(eq, eps, c), 72)[0])
            if val.max() <= best + 1e-12: break
            p, best = c[val.argmax()], val.max()
        V, _ = simulate(start(eq, eps, [p]), 700)
        inside = bool(((V >= L) & (V <= U)).all())
        print(f'{sys.argv[1]:>4} eps={eps:.5f} J*={J:.5f} worst {goal:>4}: level in [{V.min():.5f}, {V.max():.5f}]'
              f' stays in window: {inside}; after 700 years {V[-1,0]:.5f}', flush=True)
elif __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[2])); M = 150
    X = np.zeros((M, 3, N + 1))
    for n in range(M):                                          # random blocks, a third close to no infection
        for B in BL: X[n][:, B] = rng.dirichlet((.4, .4, .4))[:, None]
        if n % 3 == 0:
            f = 10.**rng.uniform(-9, -1); d = X[n, 1]*(1 - f); X[n, 1] -= d; X[n, rng.choice([0, 2])] += d
    X[:, :, 0] = (1, 0, 0)
    V, _ = simulate((X[:, 0], X[:, 1], X[:, 2]), 700); k = round(70/h); bad = 0; hit = 0
    end = V[-1]
    for L, U, J in ((1/50, 1/20, equilibrium(1/50, 1/20)[0]), (3, 5, equilibrium(3, 5)[0])):
        inside = np.vstack([np.zeros((1, M)), np.cumsum((V >= L) & (V <= U), 0)])
        for n in range(M):
            t = np.flatnonzero(inside[k+1:, n] - inside[:-k-1, n] == k + 1)
            if len(t): hit += 1; bad += (not ((V[t[0]:, n] >= L) & (V[t[0]:, n] <= U)).all()) or abs(end[n] - J) > 1e-3*J
    print(f'random starts {M}: one life span inside a window {hit}, of these leaving it or not tending to J* {bad};'
          f' ends: low {(abs(end-.0288)<.002).sum()}, high {(abs(end-3.825)<.05).sum()}, zero {(end<1e-3).sum()}')

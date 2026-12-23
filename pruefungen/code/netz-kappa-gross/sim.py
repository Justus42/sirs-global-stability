"""Simulated mixed networks: all five cases (new, A, d0, B, Na), 2 to 5 cities, own code; also exact-equality cities and extreme edges."""
import sys; seed = sys.argv[1]; sys.argv = ['x', seed]
import numpy as np, net
from scipy.integrate import solve_ivp
from collections import Counter
rng = net.rng; city0, prep0 = net.city, net.prep
def city(kind, L):
    if kind != 'eq': return city0(kind, L)
    while True:
        c = city0('new', L)
        if c['nu'] < c['ga'] * .999: break
    c['kind'] = 'eq'; c['de'] = (c['ga'] - c['nu']) * (c['al'] + c['ka'] - c['nu']) / (c['ka'] - c['nu'])       # equality in (0)
    c['A'] = c['n'] + c['de']; c['X'] = (c['mu'] * (1 - c['p']) + c['de']) / c['A']; return c
def prep(c, xs):
    if c['kind'] == 'eq': c['kind'] = 'd0'; prep0(c, xs); c['kind'] = 'eq'
    else: prep0(c, xs)
net.city, net.prep = city, prep
far = tot = 0; slow = []; cnt = Counter(); eqc = 0
for k in range(60):
    n = rng.integers(2, 6); kinds = list(rng.choice(['new', 'A', 'd0', 'B', 'Na', 'eq'], n)); kinds[0] = 'new'
    cs, W, ci, B, Qy = net.build(kinds, 1.5); g = lambda q: np.array([c[q] for c in cs]); cnt.update(map(str, kinds))
    eq = np.r_[g('xs'), g('as_'), g('ys')]
    X0 = rng.dirichlet(np.ones(4), n)[:, :3].T * np.array([[1], [rng.choice([1, 1e-4])], [rng.choice([1, 1e-4])]]) / g('X')
    f = lambda t, X: net.flow(cs, W, X.reshape(3, n)).ravel()
    J = np.array([(f(0, eq + 1e-7 * e * eq) - f(0, eq - 1e-7 * e * eq)) / (2e-7 * (e @ eq)) for e in np.eye(3 * n)]).T
    ev = np.linalg.eigvals(J).real.max(); T = min(60 / -ev + 200, 1e5) if ev < 0 else 1e4
    so = solve_ivp(f, (0, T), X0.ravel(), method='LSODA', rtol=1e-9, atol=1e-13); dist = abs(so.y[:, -1] / eq - 1).max(); tot += 1
    if dist > 1e-4 or ev >= 0: far += 1; slow.append((kinds, dist, ev, T))
print(f"seed {seed}: {tot} mixed networks simulated, not at equilibrium: {far}, kinds {dict(cnt)}", slow[:3])

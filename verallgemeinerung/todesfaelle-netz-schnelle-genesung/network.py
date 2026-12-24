"""V' <= 0 on networks of 1 to 4 cities (kinds I, II, C mixed).  usage: network.py seed networks [noU | simulate]"""
import sys, warnings
import numpy as np
from scipy.integrate import solve_ivp
from storage import random_city, complete, storage, h
from states import reachable
warnings.filterwarnings('ignore')
rng = np.random.default_rng(int(sys.argv[1]))
mode = sys.argv[3] if len(sys.argv) > 3 else ''


def network(wide=3., other=False):
    n = int(rng.integers(1, 5))
    cs = []
    for _ in range(n):
        if other and rng.random() < .3:          # any rates with nu = 0 or eta = 0, no matter which theorem applies
            L = lambda w: np.exp(rng.uniform(-w, w))
            c = dict(mu=L(wide), al=L(wide), ka=L(wide), ga=L(wide), dl=L(wide), da=L(wide), dy=L(wide), et=0., nu=L(wide), l=L(3))
            cs.append(complete(c))
        else:
            cs.append(random_city(rng, rng.choice(['I', 'II', 'C'], p=[.4, .4, .2]), wide=wide))
    bA, bI = (np.exp(rng.normal(0, 2, (n, n))) * (rng.random((n, n)) < .8) for _ in range(2))
    bA += np.roll(np.eye(n), 1, axis=1) * .01    # strongly connected
    tot = (bA + bI).sum(1, keepdims=True)
    bA, bI = bA / tot, bI / tot                  # shares of J_k* = 1
    T = (bA + bI).T
    w, v = np.linalg.eig(T)
    cw = abs(v[:, np.argmin(abs(w - 1))].real)
    eq = np.array([c['eq'] for c in cs])
    WA, WI = bA / eq[:, [0]] / eq[:, 1], bI / eq[:, [0]] / eq[:, 2]
    return cs, eq, WA, WI, cw / cw.max(), cw / cw.max() @ bI


if mode == 'simulate':
    worst, kinds = 0, ''
    for _ in range(int(sys.argv[2])):
        cs, eq, WA, WI, cw, q = network(1., True)
        n = len(cs)

        def f(t, u):
            st = u.reshape(n, 4)
            J = st[:, 0] * (WA @ st[:, 1] + WI @ st[:, 2])
            out = np.array([c['A'] @ x + g * c['b'] for c, x, g in zip(cs, st, J)])
            out[:, 0] += [c['Lam'] for c in cs]
            return out.ravel()
        st = eq * np.exp(rng.normal(0, 2, eq.shape))
        s = solve_ivp(f, (0, 4000), st.ravel(), method='LSODA', rtol=1e-9, atol=1e-13)
        worst = max(worst, abs(s.y[:, -1].reshape(n, 4) / eq - 1).max())
    print('simulated', sys.argv[2], 'largest relative distance from the equilibrium at the end %.1e' % worst)
    sys.exit()

states = bad = nbad = nn = mixed = 0
worst, vmin = 9., 9.
for _ in range(int(sys.argv[2])):
    cs, eq, WA, WI, cw, q = network()
    n = len(cs)
    S = [reachable(c, rng, 40) for c in cs]
    m = 600
    S = [x[rng.integers(0, len(x), m)] for x in S]
    S = np.array([e + (x - e) * np.exp(-rng.uniform(0, 5, m) * (rng.random(m) < .6))[:, None] for x, e in zip(S, eq)])   # city, state, var
    J = S[:, :, 0] * (WA @ S[:, :, 1] + WI @ S[:, :, 2])
    dV, V, size = np.zeros(m), np.zeros(m), np.ones(m)
    for i, c in enumerate(cs):
        st, e = S[i], eq[i]
        sd = st @ c['A'].T + J[i][:, None] * c['b']; sd[:, 0] += c['Lam']
        g = np.array([cw[i], cw[i], q[i] / (c['rho'] * e[2])])
        r3 = st[:, :3] / e[:3]
        dV += (g * (1 - 1 / r3) * sd[:, :3]).sum(1)
        V += (g * e[:3] * h(r3)).sum(1)
        size += (g * abs(1 - 1 / r3) * abs(sd[:, :3])).sum(1)
        if mode != 'noU':
            vp = None
            if c['kind'] == 'I':
                vp = .99 * np.minimum(1, st[:, 0] / e[0] / (1 + c['eps'])) * np.exp(-rng.uniform(0, 3, m))
            U, dU, marg, fr = storage(c, st, J[i], vp)
            dV += cw[i] * dU; V += cw[i] * U; size += cw[i] * abs(dU)
    v = dV / size
    states += m; nn += 1; k = (v > 1e-9).sum(); bad += k; nbad += k > 0
    mixed += len({c['kind'] for c in cs}) > 1
    worst = min(worst, -v.max()); vmin = min(vmin, (V / size).min())
print(mode or 'full V', '| networks', nn, 'mixed', mixed, 'states', states, '| networks with V\' > 0:', nbad, 'states', bad,
      'smallest -V\' %.1e' % worst, 'smallest V %.1e' % vmin)

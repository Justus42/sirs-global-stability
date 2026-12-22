"""V' of SATZ.md, computed directly from the model, at random states; and simulations.

usage: python3 check.py {zero|one} [seconds] [control]     sim: python3 check.py sim [seconds]
  zero     R0 <= 1, death rates without any order: V = sum c (y + S/x0)
  one      R0 > 1, condition (B) in every city:    V = sum c (G(y) + S_eps/x* + U)
  control  S scaled by 0.1. Violations must appear.
  sim      R0 in (0.5, 5), any rates: distance to the predicted equilibrium at the end
Floating point: a hint, not a proof."""
import sys, time
import numpy as np

rng = np.random.default_rng(20261222)
lg = lambda s, n: np.exp(rng.normal(size=n) * s)


def city(ms, mi, mr, g, d, nu):
    r, a, e = g + mi, ms + nu, d + mr
    L, M, k = r * e - g * d, a * e - d * nu, r + e
    B = e * M + a * r * r + g * d * (r + a + e)
    c0, c1, c2 = r * M, M + r * (a + e), r + a + e
    T = np.array([[-L, -k, -1], [M, a + e, 1], [g * a - nu * r, g - nu, 0]])          # state = T xi
    H = np.array([[c1 * L + c0 * k, c2 * L + c0, L], [c2 * L + c0, c2 * k + c1 - L, k], [L, k, 1]])
    eps = min(a, r * M / L, B / (r * r + e * e + 2 * g * d))
    K = np.array([[2 * k * L, 2 * L, 0], [2 * L, 2 * k, 0], [0, 0, 0]])               # hessian of k x1^2+2L x1 x0+kL x0^2
    x0 = ms * e / M; t = (r * e - g * d) / M
    return dict(r=r, a=a, e=e, L=L, M=M, T=T, H=H, K=K, eps=eps, x0=x0, t=t)


def network(mode, control):
    n = rng.integers(1, 5); R = lg(1.5, (n, 6)); R[:, 5] *= rng.random(n) < .7
    C = [city(*q) for q in R]; g, d, nu, ms = R[:, 3], R[:, 4], R[:, 5], R[:, 0]
    r, a, e, x0, t = (np.array([c[k] for c in C]) for k in ('r', 'a', 'e', 'x0', 't'))
    W = lg(1.5, (n, n)) ; cs = lg(1.5, n) * (rng.random(n) < .6)
    if mode == 'one':
        eps = np.array([c['eps'] for c in C]); X = np.zeros(n)
        for i in range(n):                                            # equilibrium with F*/bound in the wanted range
            for _ in range(4000):
                X[i] = x0[i] * (1 - rng.random()**2 if rng.random() < .5 else rng.random()); al, P1 = ms[i] / X[i], ms[i] / X[i] / a[i]
                bound = min(eps[i] * (1 + P1), 2 * (eps[i] - a[i] + al)) if P1 >= 1 else 2 * eps[i] * P1
                f = r[i] * (x0[i] - X[i]) / (t[i] * X[i]) / bound
                if 0 < f < .98: break
            else: X[i] = np.nan
        if np.isnan(X).any(): return None
        Y = (x0 - X) / t; cs = cs / Y; sat = Y / (1 + cs * Y); W *= (r * Y / (X * (W @ sat)))[:, None]
        b = X[:, None] * W * sat; A = b / b.sum(1)[:, None]
        m = np.abs(np.linalg.svd(A.T - np.eye(n))[2][-1]); return R, C, W, cs, m / b.sum(1), X, Y, (g * Y + nu * X) / e
    N = x0[:, None] * W / r; R0 = np.abs(np.linalg.eigvals(N)).max(); W *= (1 if rng.random() < .5 else rng.uniform(.3, 1)) / R0
    N = x0[:, None] * W / r; w, U = np.linalg.eig(N.T); c = np.abs(U[:, np.argmax(w.real)].real)
    return R, C, W, cs, c, x0, 0 * x0, nu * x0 / e


def run(mode, seconds, control):
    t0 = time.time(); nets = bad = states = 0; worst = -np.inf
    while time.time() - t0 < seconds:
        net = network(mode, control)
        if net is None: continue
        R, C, W, cs, c, X, Y, Z = net; n = len(c)
        if max(np.linalg.cond(q['T']) for q in C) > 1e7: continue      # V needs T invertible, the proof does not
        ms, mi, mr, g, d, nu = R.T; r, a, e = g + mi, ms + nu, d + mr
        K = 2000; sc = rng.choice([.05, .5, 1.5, 4], size=(K, 1, 1)); q = np.exp(rng.normal(size=(K, n, 3)) * sc)
        x, z = X * q[..., 0], (Z + (Z == 0) * g / e) * q[..., 2]
        y = (Y if mode == 'one' else X) * q[..., 1] * np.where(rng.random((K, 1)) < .3, 1e-6, 1)
        F = (y / (1 + cs * y)) @ W.T; J = x * F
        dx, dy, dz = ms - a * x + d * z - J, J - r * y, g * y + nu * x - e * z
        T = []
        for i, q_ in enumerate(C):
            H = q_['H'] - (q_['eps'] * q_['K'] if mode == 'one' else 0); Ti = np.linalg.inv(q_['T']); P = Ti.T @ H @ Ti
            s = np.stack([x[:, i] - X[i], y[:, i] - Y[i], z[:, i] - Z[i]], 1); ds = np.stack([dx[:, i], dy[:, i], dz[:, i]], 1)
            dS = np.einsum('ki,ij,kj->k', s, P, ds) / X[i]
            if mode == 'zero':
                T += [c[i] * dy[:, i], c[i] * dS * (.1 if control else 1)]
            else:
                p = x[:, i] / X[i]; P1 = ms[i] / X[i] / a[i]
                T += [c[i] * (1 - Y[i] / y[:, i]) * dy[:, i], c[i] * dS * (.1 if control == 'control' else 1),
                      -c[i] * np.where(p < P1, (1 - p)**2 / p, 0) * dx[:, i]]
        T = np.array(T); rel = T.sum(0) / (np.abs(T).sum(0) + 1e-300); nets += 1; states += K
        worst = max(worst, rel.max()); bad += rel.max() > 1e-7
    print(f'{mode}{" " + control if control else ""}: {nets} networks, {states} states, networks with V\' > 0: {bad}, largest relative V\': {worst:.1e}')


def sim(seconds):
    from scipy.integrate import solve_ivp
    t0 = time.time(); res = {'R0 <= 1': [], 'R0 > 1': []}; viol = 0
    while time.time() - t0 < seconds:
        R, C, W, cs, c, x0, _, z0 = network('zero', ''); n = len(c); ms, mi, mr, g, d, nu = R.T; r, a, e = g + mi, ms + nu, d + mr
        N = x0[:, None] * W / r; R0 = np.exp(rng.uniform(np.log(.5), np.log(5))); W *= R0 / np.abs(np.linalg.eigvals(N)).max()
        if abs(R0 - 1) < .03: continue
        t = np.array([q['t'] for q in C]); y = x0 / t
        for _ in range(100000):                                       # largest fixed point of Phi
            F = W @ (y / (1 + cs * y)); yn = x0 * F / (r + t * F)
            if np.abs(yn - y).max() < 1e-13 * y.max() + 1e-300: break
            y = yn
        x = x0 - t * y; E = np.r_[x, y, (g * y + nu * x) / e]
        f = lambda _, s: (lambda x, y, z, J: np.r_[ms - a * x + d * z - J, J - r * y, g * y + nu * x - e * z])(
            s[:n], s[n:2 * n], s[2 * n:], s[:n] * (W @ (s[n:2 * n] / (1 + cs * s[n:2 * n]))))
        s0 = np.r_[x0, x0, x0] * lg(2, 3 * n); T_ = 400 / min(ms.min(), mi.min(), mr.min(), r.min(), e.min())
        o = solve_ivp(f, (0, T_), s0, method='LSODA', rtol=1e-8, atol=1e-13)
        res['R0 > 1' if R0 > 1 else 'R0 <= 1'].append(np.abs(o.y[:, -1] - E).max() / E.max())
        viol += np.any((ms > mi) | (ms > mr))
    for k, v in res.items(): print(f'sim {k}: {len(v)} networks, largest relative distance at the end {max(v):.1e}')
    print(f'networks violating muS <= muI, muR in some city: {viol}')


mode = sys.argv[1]; sec = float(sys.argv[2]) if len(sys.argv) > 2 else 20
sim(sec) if mode == 'sim' else run(mode, sec, sys.argv[3] if len(sys.argv) > 3 else '')

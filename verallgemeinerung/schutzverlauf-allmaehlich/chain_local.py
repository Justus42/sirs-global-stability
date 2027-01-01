"""Same question for chains of stages: fully protected (rate c), then susceptibilities s1 <= s2 <= ... with rates d1, d2, ..., last stage
fully susceptible. Smallest |num|^2/|den|^2 margin: 1 - max |j/f| over w, F."""
import numpy as np
rng = np.random.default_rng(1)


def gain(c, s, d, F, w):
    s = np.array([0, *s, 1.]); r = np.array([c, *d, 0.]); m = len(s)
    A = np.diag(-(r+F*s))+np.diag(r[:-1], -1)
    n = np.linalg.solve(A, -np.eye(m)[0]); n /= n.sum(); S = s@n; J = S*F
    # dn' = A dn - F f s n + J j e0;  j = f + s.dn/S
    M = np.linalg.solve(1j*w*np.eye(m)-A, np.stack([-F*s*n, J*np.eye(m)[0]], 1)); a, b = s@M/S
    return abs((1+a)/(1-b))


def margin(c, s, d):
    return min((1-gain(c, s, d, F, w), F, w) for F in np.logspace(-2, 3, 26)*max(d) for w in np.logspace(-2, 3, 41)*max(d))


if __name__ == '__main__':
    print('one partial stage, 300 random:', min(margin(10**rng.uniform(-2, 2), [rng.uniform()], [1.])[0] for _ in range(300)))
    print('two partial stages: gaps d1(s1-0), d2(s2-s1)... rule "slope falls": s1*c? tested below')
    bad = []; good = []
    for _ in range(1500):
        c = 10**rng.uniform(-1, 2); s = np.sort(rng.uniform(size=2)); d = 10**rng.uniform(-1, 1, 2)
        m = margin(c, s, d)[0]; sl = np.array([(s[1]-s[0])*d[0], (1-s[1])*d[1]])
        (bad if m < -1e-9 else good).append((c, *s, *d, m))
    bad = np.array(bad); print('two partial stages: unstable for some profile', len(bad), 'of 1500')
    np.set_printoptions(precision=3, suppress=True, linewidth=150)
    if len(bad): print(' c s1 s2 d1 d2 margin'); print(bad[np.argsort(bad[:, -1])][:15]); print('largest s1 among bad', bad[:, 1].max(), ' largest s2-s1..', (bad[:, 1]/bad[:, 2]).max())

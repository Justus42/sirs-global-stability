"""Simulation of random irreducible networks with protection in two steps. Floating point, a hint and no proof.
Explicit Euler steps of length H; the force of infection is the sum over the stored infections. The equilibrium is computed
on its own from F = K q(F) with the same discretised matrix K, from two very different first guesses.
Controls that must NOT settle at the equilibrium with infection: no infection at the start, and a network that is cut."""
import numpy as np
rng = np.random.default_rng(20270101)
H, T = 0.04, 400.0

def q_of(F, c, d, s):
    g = F * (d + s * F) / (d + F)
    return c * g / (c + g)

def equilibrium(K, c, d, s, F):
    for _ in range(20000):
        G = K @ q_of(F, c, d, s)
        if np.max(np.abs(G - F)) < 1e-15: break
        F = G
    q = q_of(F, c, d, s)
    return q / (d + s * F), q / c, F

def network(n, cut=False):
    c, d, s = rng.uniform(.2, 2, n), rng.uniform(.05, 2, n), rng.uniform(.03, .97, n)
    m = int(14 / c.min() / H); a = (np.arange(m) + .5) * H
    on = np.eye(n, k=1) + np.eye(n, k=1 - n) + (rng.random((n, n)) < .3) > 0    # a ring and some more links
    if cut: on[:] = True; on[0] = False                                          # nobody infects people of city 0
    lam = np.zeros((n, n, m))
    for i in range(n):
        for j in range(n):
            if on[i, j]:
                b = rng.uniform(0, 2) / c[j]; e = b + rng.uniform(.3, 2) / c[j]   # infectious only between b and e
                lam[i, j] = rng.uniform(.2, 1) * ((a >= b) & (a < e)) * np.exp(-c[j] * a)
    K = lam.sum(2) * H
    R0 = np.exp(rng.uniform(np.log(1.3), np.log(15)))
    f = R0 / np.abs(np.linalg.eigvals(K)).max()
    return c, d, s, lam * f, K * f, R0

def run(c, d, s, lam, start, only=0):
    n, _, m = lam.shape; N = int(T / H); J = np.zeros((n, N + m))
    w = rng.dirichlet(np.ones(3), n); p, z = w[:, 0].copy(), w[:, 1].copy()
    L = lam[:, :, ::-1]; low = 1.
    for k in range(N):
        t = k * H
        F = np.einsum('ijk,jk->i', L, J[:, k:k + m]) * H
        F[only] += start * np.exp(-t) * (t < 3)
        new = (1 - p - z + s * p) * F
        J[:, k + m] = new
        p, z = p + H * (c * z - d * p - s * F * p), z + H * (new - c * z)
        low = min(low, p.min(), z.min(), (1 - p - z).min())
    return p, z, F, low

def dist(a, b): return max(np.max(np.abs(x - y)) for x, y in zip(a, b))

worst = two = 0.; low = 1.
for r in range(12):
    n = 2 + r % 3
    c, d, s, lam, K, R0 = network(n)
    E = equilibrium(K, c, d, s, np.full(n, 50.)); E2 = equilibrium(K, c, d, s, np.full(n, 1e-6))
    X = run(c, d, s, lam, .05, r % n)
    worst, two, low = max(worst, dist(X[:3], E)), max(two, dist(E, E2)), min(low, X[3])
    print(f'{n} cities, R0 = {R0:5.2f}, distance to the equilibrium at t = {T:.0f}: {dist(X[:3], E):.1e}')
print(f'largest distance {worst:.1e}, two first guesses differ by {two:.1e}, smallest fraction {low:.1e}')
c, d, s, lam, K, R0 = network(3); E = equilibrium(K, c, d, s, np.full(3, 1.))
print(f'control, no infection at the start: distance {dist(run(c, d, s, lam, 0.)[:3], E):.2f}')
c, d, s, lam, K, R0 = network(3, cut=True)
X = run(c, d, s, lam, .05, 1)
print(f'control, city 0 cut off and infection only in city 1: F in city 0 = {X[2][0]:.1e}, elsewhere {X[2][1:].min():.1e}')

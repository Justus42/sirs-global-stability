"""Network epidemic with waning immunity and vaccination, general infection stages.

City i:  x' = mu(1-pb-x) - nu x + de z - J        J = x * sum_q W[i,q] I_q   (stages q of all cities)
         I_q' = b_q J + sum_p t_pq I_p - (rho_q + mu + sum_p t_qp) I_q
         z' = mu pb + nu x + sum_q rho_q I_q - (de + mu) z
nu = vaccination rate of susceptibles, pb = share of newborns vaccinated.
A network is a dict: city (city index of each stage), b, t (stage x stage, t[p,q] rate p -> q), rho, W (cities x stages),
mu, nu, de, pb (per city).
"""
import numpy as np


def rhs(P, x, I, z):
    """x, z: (m, n) arrays, I: (m, stages)."""
    c = P["city"]
    J = x * (I @ P["W"].T)
    out = P["rho"] + P["mu"][c] + P["t"].sum(1)
    dI = P["b"] * J[:, c] + I @ P["t"] - out * I
    rec = np.zeros_like(x)
    for q, i in enumerate(c):
        rec[:, i] += P["rho"][q] * I[:, q]
    dx = P["mu"] * (1 - P["pb"] - x) - P["nu"] * x + P["de"] * z - J
    dz = P["mu"] * P["pb"] + P["nu"] * x + rec - (P["de"] + P["mu"]) * z
    return dx, dI, dz


def derived(P):
    """A, X0 (susceptible share without infection), u_q (stage content per unit J), next-generation matrix K."""
    c, n = P["city"], len(P["mu"])
    A = P["mu"] + P["nu"] + P["de"]
    X0 = (P["mu"] * (1 - P["pb"]) + P["de"]) / A
    M = np.diag(P["rho"] + P["mu"][c] + P["t"].sum(1)) - P["t"].T
    u = np.linalg.solve(M, P["b"])                 # zero transitions between cities, so this is per city
    K = np.array([[X0[i] * (P["W"][i] * u)[c == j].sum() for j in range(n)] for i in range(n)])
    return A, X0, u, K


def equilibrium(P):
    """Endemic equilibrium (x, I, z), or None if R0 <= 1.  J solves J = (1 - T J) K J, monotone iteration + Newton."""
    A, X0, u, K = derived(P)
    c, n = P["city"], len(A)
    if np.abs(np.linalg.eigvals(K)).max() <= 1 + 1e-9:
        return None
    L = np.array([u[c == j].sum() for j in range(n)])
    T = (1 + P["de"] * L) / (A * X0)
    J = 1 / T
    for _ in range(20000):
        g = K @ J
        new = g / (1 + T * g)
        if np.abs(new / J - 1).max() < 1e-13:
            break
        J = new
    for _ in range(4):
        g = K @ J
        J = J - np.linalg.solve(np.eye(n) + np.diag(T * g) - (1 - T * J)[:, None] * K, J - (1 - T * J) * g)
    x, I = X0 * (1 - T * J), u * J[c]
    return x, I, 1 - x - np.array([I[c == j].sum() for j in range(n)])


def couplings(P, eq):
    """c_i (equal row and column sums) and v_q, the weight of G(I_q)/F_q, see SATZ.md step 1."""
    x, I, z = eq
    c, n = P["city"], len(x)
    be = x[:, None] * P["W"] * I
    M = np.array([[be[i, c == j].sum() for j in range(n)] for i in range(n)])
    C = np.abs(np.linalg.svd((np.diag(M.sum(1)) - M).T)[2][-1])
    Q = C @ be
    F = (P["rho"] + P["mu"][c] + P["t"].sum(1)) * I
    pi = P["t"].T * I / F[:, None]                 # pi[q,p] = t_pq I_p / F_q
    v = np.linalg.solve(np.eye(len(I)) - pi.T, Q)
    return C, C * M.sum(1), v, F


def random_stages(rng, equal_rate, n=None, spread=1.5):
    """Random network, 1-3 stages per city.  equal_rate: all stages of a city share the direct recovery rate."""
    n = n or rng.integers(1, 5)
    ln = lambda *s: np.exp(rng.normal(0, spread, s))
    k = rng.integers(1, 4, n)
    c = np.repeat(np.arange(n), k)
    S = len(c)
    b, t = np.zeros(S), np.zeros((S, S))
    for i in range(n):
        q = np.flatnonzero(c == i)
        b[q] = rng.random(len(q)) * (rng.random(len(q)) < .5)
        b[q[0]] += .1
        b[q] /= b[q].sum()
        t[np.ix_(q, q)] = np.triu(ln(len(q), len(q)), 1) + np.tril(ln(len(q), len(q)), -1) * (rng.random((len(q), len(q))) < .3)
    ring = np.zeros((n, n))
    ring[np.arange(n), (np.arange(n) + 1) % n] = 1
    W = (np.maximum(ring, rng.random((n, n)) < .5)[:, c]) * ln(n, S) * (rng.random((n, S)) < .7)
    for i in range(n):                             # keep the ring: the last stage of the next city infects i
        W[i, np.flatnonzero(c == (i + 1) % n)[-1]] = ln(1)[0]
    rho = ln(n)[c] if equal_rate else ln(S)
    return dict(city=c, b=b, t=t, rho=rho, W=W, mu=ln(n) * rng.choice([0, 1]), nu=ln(n) * rng.choice([.1, 1, 10], n),
                de=ln(n), pb=rng.random(n) * rng.choice([0, 1]))


def random_states(rng, eq, city, m):
    """Positive states with city sums 1: near the equilibrium, and far away including the boundary."""
    x, I, z = eq
    e = np.concatenate([x, I, z])
    cc = np.concatenate([np.arange(len(x)), city, np.arange(len(x))])
    s = e * np.exp(rng.normal(size=(m, len(e))) * rng.choice([1e-3, .03, .3, 1, 3], (m, 1)))
    far = rng.random(m) < .4
    s[far] = np.exp(rng.uniform(-20, 0, (far.sum(), len(e))) * rng.choice([.1, .4, 1], (far.sum(), 1)))
    for i in range(len(x)):
        s[:, cc == i] /= s[:, cc == i].sum(1, keepdims=True)
    n = len(x)
    return s[:, :n], s[:, n:-n], s[:, -n:]

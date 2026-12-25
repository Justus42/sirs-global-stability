"""SIRS on an arbitrary directed network, written for the review of PR 296 without using the author's programs.
x = 1 - y - z;  y_i' = x_i (W y)_i - g_i y_i,  z_i' = g_i y_i - d_i z_i."""
import numpy as np
from scipy.integrate import solve_ivp

def closure(W):
    """R[i, j]: the infection can get from j to i (R[i, i] = True)."""
    n = len(W); R = np.eye(n, dtype=bool) | (W > 0)
    for k in range(n): R |= R[:, [k]] & R[[k], :]
    return R

def parts(W):
    R = closure(W); M = R & R.T; seen = []
    for i in range(len(W)):
        if not any(i in p for p in seen): seen.append(list(np.flatnonzero(M[i])))
    return seen

def r0(W, g): return max(abs(np.linalg.eigvals(W / g[:, None])))

def support(W, g, B, label=None):
    """T(B) of the theorem. label: list of (part, True/False) if it is known which parts are self-sustaining."""
    R = closure(W); A = R[:, list(B)].any(1); T = np.zeros(len(W), bool)
    for C, big in label or [(C, r0(W[np.ix_(C, C)], g[C]) > 1) for C in parts(W)]:
        if big and A[C[0]]: T |= R[:, C].any(1)
    return T

def equilibrium(W, g, d, T):
    """Equilibrium with y > 0 exactly on T: Newton in u = log F after a fixed-point start."""
    n = len(g); y = np.zeros(n); K = np.flatnonzero(T)
    if len(K):
        V, a, k = W[np.ix_(K, K)], g[K], 1 + g[K] / d[K]; u = np.full(len(K), .5)
        for _ in range(3000): F = V @ u; u = F / (a + k * F)
        for _ in range(60):
            F = V @ u; q = a + k * F; r = F / q - u
            u = u + np.linalg.solve(np.eye(len(K)) - (a / q**2)[:, None] * V, r)
            if abs(r).max() < 1e-15: break
        assert u.min() > 0
        y[K] = u
    return y, g * y / d

def field(W, g, d, y, z): J = (1 - y - z) * (W @ y); return J - g * y, g * y - d * z

def run(W, g, d, y0, z0, times):
    """States at the given times. RK4 with tiny steps up to t0, then log y (cities that are ever infected) and z."""
    n = len(g); s = 1 / (1 + W.sum(1).max() + g.max() + d.max()); h = s / 100
    y, z = y0.astype(float).copy(), z0.astype(float).copy()
    f = lambda y, z: field(W, g, d, y, z)
    for _ in range(300):
        a = f(y, z); b = f(y + h/2*a[0], z + h/2*a[1]); c = f(y + h/2*b[0], z + h/2*b[1]); e = f(y + h*c[0], z + h*c[1])
        y = y + h/6*(a[0] + 2*b[0] + 2*c[0] + e[0]); z = z + h/6*(a[1] + 2*b[1] + 2*c[1] + e[1])
    A = closure(W)[:, y0 > 0].any(1); assert (y[A] > 0).all() and (y[~A] == 0).all()
    K = np.flatnonzero(A); m = len(K); V, a, b = W[np.ix_(K, K)], g[K], d[K]; t0 = 300 * h; off = z[~A]
    def F(t, u):
        L, zz = u[:m], u[m:]; yy = np.exp(L); E = V * np.exp(np.clip(L[None, :] - L[:, None], -700, 700))
        return np.r_[(1 - yy - zz) * E.sum(1) - a, a * yy - b * zz]
    def D(t, u):
        L, zz = u[:m], u[m:]; yy = np.exp(L); E = V * np.exp(np.clip(L[None, :] - L[:, None], -700, 700)); q = E.sum(1); x = 1 - yy - zz
        return np.block([[x[:, None] * E - np.diag(x * q + yy * q), -np.diag(q)], [np.diag(a * yy), -np.diag(b)]])
    s = solve_ivp(F, (t0, max(times)), np.r_[np.log(y[K]), z[K]], method='Radau', jac=D, rtol=1e-8, atol=1e-10, t_eval=sorted(times))
    if not s.success: raise RuntimeError(s.message)
    out = []
    for i, t in enumerate(sorted(times)):
        Y = np.zeros(n); Z = np.zeros(n); Y[K] = np.exp(s.y[:m, i]); Z[K] = s.y[m:, i]; Z[~A] = off * np.exp(-d[~A] * (t - t0)); out.append((Y, Z))
    return out

def network(rng, nmax=8, critical=0.):
    """Random digraph (not built from blocks). Every part gets its own R0; with probability `critical` exactly 1 (weights on a cycle)."""
    n = rng.integers(2, nmax + 1); W = (rng.random((n, n)) < rng.uniform(.5, 2.) / n) * 10 ** rng.uniform(-3, 1, (n, n))
    g = 10 ** rng.uniform(-1, 1, n); d = 10 ** rng.uniform(-2.5, 1, n); label = []
    for C in parts(W):
        ix = np.ix_(C, C); R = r0(W[ix], g[C])
        if R < 1e-12: W[ix] = 0; label.append((C, False)); continue
        if rng.random() < critical:            # exactly 1 up to rounding: rows of diag(1/g)W[C, C] sum to 1
            W[ix] *= (g[C] / W[ix].sum(1))[:, None]; label.append((C, False)); continue
        t = rng.choice([rng.uniform(.1, .93), rng.uniform(1.07, 1.5), rng.uniform(1.5, 8)]); W[ix] *= t / R; label.append((C, t > 1))
    return W, g, d, label

def start(rng, n):
    B = np.flatnonzero(rng.random(n) < rng.choice([.15, .4, .8]))
    if not len(B): B = rng.integers(0, n, 1)
    y0 = np.zeros(n); q = rng.dirichlet([1, 1, 1], n); y0[B] = q[B, 0] * 10 ** rng.choice([0, rng.uniform(-3, 0), rng.uniform(-12, -3)])
    z0 = np.minimum(q[:, 1], 1 - y0); w = rng.random()
    if w < .15: z0 = 1 - y0                    # nobody susceptible
    elif w < .3: z0[:] = 0                     # nobody immune
    return B, y0, z0

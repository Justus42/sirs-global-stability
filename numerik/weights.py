"""Search for weights a, b, c >= 0 such that
    V = sum a_i/2 (x_i-x_i*)^2 + b_i/2 (z_i-z_i*)^2 + c_i (y_i-y_i*-y_i* ln(y_i/y_i*))
decreases along the SIRS flow. V' is linear in the weights: V'(state) = phi(state).w.

Semi-infinite linear programme with cutting planes:
  LP:        maximise t  s.t.  phi_hat(s_k).w <= -t on all states found so far,
             w >= 0, sum w = 1
  adversary: maximise phi_hat(s).w over all states.
phi_hat is phi scaled to unit length, so states near the equilibrium or near
y = 0 (where V' itself is tiny) count fully and no absolute tolerance is hidden.

"feasible"   : t > 0 and the adversary finds no violation (numerical hint only)
"infeasible" : t < 0; the LP multipliers form a certificate, checked exactly in
               certificates.py
"undecided"  : anything else
"""
import numpy as np
from scipy.optimize import linprog

from model import equilibrium


H_MAX = 30  # bound for logit(z/(1-y)); x is then at least about 1e-13
CUT_EPS = 1e-5  # distance from s* of the state standing for an equilibrium cut


class System:
    def __init__(self, W, gamma, delta, reverse=False):
        self.W, self.gamma, self.delta = W, gamma, delta
        self.n = len(gamma)
        self.x, self.y, self.z = equilibrium(W, gamma, delta)
        self.g = W @ self.y
        self.sign = -1.0 if reverse else 1.0  # time reversal: negative control
        # Column scaling: weights of size one are comparable (cf. point 2).
        self.scale = np.concatenate([1 / self.x, delta / (self.x * gamma), np.ones(self.n)])
        self.quad = self._quadratic_forms()

    def phi(self, y, z):
        """Rows phi(state), shape (m, 3n). Avoids cancellation near s*."""
        dy, dz = y - self.y, z - self.z
        dx = -dy - dz
        x = self.x + dx
        dG = dy @ self.W.T
        G = y @ self.W.T
        xdot = -(dx * self.g + x * dG) + self.delta * dz
        zdot = self.gamma * dy - self.delta * dz
        near = (dx * self.g + x * dG - self.gamma * dy) / y
        growth = np.where(y > 0.5 * self.y, near, x * G / y - self.gamma)
        return self.sign * np.hstack([dx * xdot, dz * zdot, dy * growth]) * self.scale

    def _quadratic_forms(self):
        """Symmetric Q_k with phi_k = d'Q_k d + O(d^3), d = (dy/y*, dz/z*)."""
        n, S = self.n, np.concatenate([self.y, self.z])
        I = np.eye(n)
        Dy, Dz = np.hstack([I, 0 * I]), np.hstack([0 * I, I])
        Dx = -Dy - Dz
        inf = self.g[:, None] * Dx + self.x[:, None] * (self.W @ Dy)
        lin = [(Dx, -inf + self.delta[:, None] * Dz),
               (Dz, self.gamma[:, None] * Dy - self.delta[:, None] * Dz),
               (Dy / self.y[:, None], inf - self.gamma[:, None] * Dy)]
        Q = []
        for left, right in lin:
            for i in range(n):
                q = np.outer(left[i], right[i])
                Q.append((q + q.T) / 2 * np.outer(S, S))
        return self.sign * np.array(Q) * self.scale[:, None, None]


def decode(q, n):
    """q = (log y, logit of z/(1-y)) -> state in the open simplex product."""
    y = np.exp(np.minimum(q[:, :n], -1e-12))
    return y, (1 - y) / (1 + np.exp(-q[:, n:]))


def encode(y, z):
    h = z / (1 - y)
    return np.hstack([np.log(y), np.log(h) - np.log1p(-h)])


def unit(rows):
    return rows / np.maximum(np.linalg.norm(rows, axis=1, keepdims=True), 1e-300)


def sample_states(sys_, rng, m):
    """Mixture of four families; the second one targets y -> 0."""
    n, k = sys_.n, m // 4
    star = encode(sys_.y[None], sys_.z[None])[0]
    logit = lambda size: rng.logistic(size=size) * 1.5
    # 1. broad: y_i independent over ten decades
    broad = np.hstack([-rng.exponential(3.0, (k, n)), logit((k, n))])
    # 2. near y = 0: common factor down to 1e-12, moderate ratios, z near z* or free
    ratio = np.log(sys_.y) + rng.normal(size=(k, n)) * 1.5
    rho = -rng.uniform(0, np.log(1e12), (k, 1))
    width = 10 ** rng.uniform(-2, 0.7, (k, 1))
    zpart = star[n:] + rng.normal(size=(k, n)) * width
    small = np.hstack([ratio + rho, zpart])
    # 3. all scales around the equilibrium
    eps = 10 ** rng.uniform(-4, 0.7, (k, 1))
    local = star + rng.normal(size=(k, 2 * n)) * eps
    # 4. y moderate relative to y*, z anywhere
    mid = np.hstack([np.log(sys_.y) + rng.normal(size=(k, n)) * 2, logit((k, n))])
    q = np.vstack([broad, small, local, mid])
    q[:, :n] = np.clip(q[:, :n], -40, -1e-9)
    q[:, n:] = np.clip(q[:, n:], -H_MAX, H_MAX)
    return q


def balanced_small_states(sys_, w, rng, m):
    """Worst infection ratios for y -> 0 at random z.

    For y -> 0 only -sum_ij A_ij y_j/y_i with A_ij = c_i y_i* x_i W_ij depends on
    the ratios. In log y this is concave, and coordinate ascent (matrix
    balancing) finds its maximum.
    """
    n = sys_.n
    star = encode(sys_.y[None], sys_.z[None])[0]
    h = np.vstack([star[n:] + rng.normal(size=(m // 2, n)) * 10 ** rng.uniform(-2, 0.7, (m // 2, 1)),
                   rng.logistic(size=(m - m // 2, n)) * 3])
    h = np.clip(h, -H_MAX, H_MAX)
    x = 1 / (1 + np.exp(h))
    c = np.maximum(w[2 * n:], 1e-14)
    A = (c * sys_.y * x)[:, :, None] * (sys_.W * (1 - np.eye(n)))
    log_y = np.zeros((m, n))
    if n > 1:
        for _ in range(30 if n > 2 else 1):
            for i in range(n):
                r = np.sum(A[:, i, :] * np.exp(log_y - log_y[:, i:i + 1]), axis=1)
                k = np.sum(A[:, :, i] * np.exp(log_y[:, i:i + 1] - log_y), axis=1)
                log_y[:, i] = np.clip(log_y[:, i] + 0.5 * np.log(r / k), -40, 40)
    log_y -= log_y.max(1, keepdims=True)
    rho = np.log(sys_.y.min()) - rng.uniform(0, np.log(1e8), (m, 1))
    return np.hstack([np.clip(log_y + rho, -40, -1e-9), h])


def mixed_states(sys_, rng, m):
    """Some cities near a corner of their simplex, the others ordinary.

    Corner cities: y = y* 10^-U(0.5,12) and x either proportional to y (almost all
    immune), or free. Without this family violations with only ONE city near
    y = 0 were missed (review of pull request 4).
    """
    n = sys_.n
    star = encode(sys_.y[None], sys_.z[None])[0]
    width = 10 ** rng.uniform(-2, 0.5, (m, 1))
    q = star + rng.normal(size=(m, 2 * n)) * np.hstack([width] * (2 * n))
    y = sys_.y * 10 ** -rng.uniform(0.5, 12, (m, n))
    x = np.minimum(y * 10 ** rng.uniform(-3, 3, (m, n)), 0.99)
    h = np.where(rng.random((m, n)) < 0.7, np.log((1 - y - x).clip(1e-3)) - np.log(x),
                 rng.logistic(size=(m, n)) * 3)
    corner = rng.random((m, n)) < 0.5
    q[:, :n] = np.clip(np.where(corner, np.log(y), q[:, :n]), -40, -1e-9)
    q[:, n:] = np.clip(np.where(corner, h, q[:, n:]), -H_MAX, H_MAX)
    return q


def adversary(sys_, w, rng, m=8000, top=48, rounds=40, tries=12, known=None):
    """States maximising phi_hat.w: sampling plus adaptive local search.

    known: states of earlier cuts, used as additional starting points.
    """
    n = sys_.n
    f = lambda q: unit(sys_.phi(*decode(q, n))) @ w
    families = np.array_split(sample_states(sys_, rng, m), 4)
    families += [balanced_small_states(sys_, w, rng, m // 4), mixed_states(sys_, rng, m // 2)]
    if known is not None and len(known):
        families.append(known)
    q = np.vstack(families)
    val = f(q)
    # best of each family, so no region is dropped early
    ends = np.cumsum([len(p) for p in families])
    fam = [np.arange(e - len(p), e) for e, p in zip(ends, families)]
    pick = np.concatenate([idx[np.argsort(-val[idx])[: top // 4]] for idx in fam])
    q, val = q[pick], val[pick]
    star = encode(sys_.y[None], sys_.z[None])[0]
    step = np.clip(0.3 * np.linalg.norm(q - star, axis=1), 1e-6, 1.0)
    for _ in range(rounds):
        # single coordinates move on different scales: ridges can be narrow
        spread = 10 ** -rng.uniform(0, 3, (len(q), tries, 2 * n)) * step[:, None, None]
        prop = q[:, None] + rng.normal(size=spread.shape) * spread
        prop[..., :n] = np.clip(prop[..., :n], -40, -1e-9)
        prop[..., n:] = np.clip(prop[..., n:], -H_MAX, H_MAX)
        v = f(prop.reshape(-1, 2 * n)).reshape(len(q), tries)
        b = v.argmax(1)
        best = v[np.arange(len(q)), b]
        up = best > val
        q[up], val[up] = prop[np.arange(len(q)), b][up], best[up]
        step *= np.where(up, 1.6, 0.6)
    return q, val


def local_cut(sys_, w):
    """Worst direction at the equilibrium (exact limit of phi there)."""
    lam, vec = np.linalg.eigh(np.tensordot(w, sys_.quad, axes=1))
    d = vec[:, -1]
    return d, np.einsum("kij,i,j->k", sys_.quad, d, d)


def solve_lp(rows):
    m, k = rows.shape
    res = linprog(np.r_[np.zeros(k), -1.0],
                  A_ub=np.hstack([rows, np.ones((m, 1))]), b_ub=np.zeros(m),
                  A_eq=np.r_[np.ones(k), 0.0][None], b_eq=[1.0],
                  bounds=[(0, None)] * k + [(-2, 2)], method="highs")
    if res.status != 0:
        raise ArithmeticError(res.message)
    return res.x[:-1], res.x[-1], -res.ineqlin.marginals


def find_weights(sys_, rng, max_iter=80, tol=1e-7, strengthen=4):
    n = sys_.n
    star = np.concatenate([sys_.y, sys_.z])
    q = sample_states(sys_, rng, 800)
    states = [np.hstack(decode(q, n))]
    rows = [unit(sys_.phi(*decode(q, n)))]
    # deterministic start cuts at the equilibrium: signed coordinate pairs
    dirs = [np.eye(2 * n)[i] + s * np.eye(2 * n)[j]
            for i in range(2 * n) for j in range(i, 2 * n) for s in (0, 1, -1) if i != j or s == 0]
    for d in dirs:
        rows.append(unit(np.einsum("kij,i,j->k", sys_.quad, d, d)[None]))
        states.append((star * (1 + CUT_EPS * d))[None])
    out = dict(status="undecided", t=None, iterations=max_iter)
    for it in range(max_iter):
        R = np.vstack(rows)
        w, t, lam = solve_lp(R)
        out.update(t=float(t), iterations=it + 1, w=(w * sys_.scale).tolist())
        if t < -tol:
            use = lam > 1e-12
            P = np.vstack(states)[use]
            # the LP multiplies unit rows; the certificate uses the raw phi
            norm = np.linalg.norm(sys_.phi(P[:, :n], P[:, n:]), axis=1)
            out.update(status="infeasible", multipliers=(lam[use] / norm).tolist(),
                       cert_y=P[:, :n].tolist(), cert_z=P[:, n:].tolist())
            strengthen -= 1  # a few more cuts widen the margin
            if strengthen < 0:
                return out
        d, row = local_cut(sys_, w)
        worst = float(unit(row[None])[0] @ w)
        # nearly active states of the LP are good starting points
        act = R @ w > -t - 0.05 * abs(t)
        known = np.vstack(states)[act]
        off = np.max(abs(known / star - 1), axis=1) > 1e-3
        known = encode(known[off, :n], known[off, n:])
        q, val = adversary(sys_, w, rng, known=known)
        if max(worst, val.max()) < 0 and t > tol:
            q, val = adversary(sys_, w, rng, m=60000, top=300, rounds=60, known=known)
            if max(worst, val.max()) < 0:
                out.update(status="feasible", worst=max(worst, float(val.max())))
                return out
        rows.append(unit(row[None]))
        states.append((star * (1 + CUT_EPS * d))[None])
        keep = val > -t
        rows.append(unit(sys_.phi(*decode(q[keep], n))))
        states.append(np.hstack(decode(q[keep], n)))
    return out

"""Independent checker for the weight ansatz of the network SIRS model.

Written for the review of pull request 4; shares no code with `numerik/`.

    x_i' = delta_i z_i - x_i sum_j W_ij y_j
    y_i' = x_i sum_j W_ij y_j - gamma_i y_i
    z_i' = gamma_i y_i - delta_i z_i

    V = sum a_i/2 (x_i-x_i*)^2 + b_i/2 (z_i-z_i*)^2 + c_i (y_i-y_i*-y_i* ln(y_i/y_i*))

V' is linear in w = (a, b, c): V'(s) = row(s).w. Parameters and states are exact
rationals, the equilibrium is enclosed by an interval Newton step (Arb balls), so
every sign reported by `certify_*` is rigorous.
"""
from fractions import Fraction

import numpy as np
from flint import arb, arb_mat, ctx, fmpq
from scipy.optimize import linprog, minimize

ctx.prec = 400


def ball(q):
    q = Fraction(q)
    return arb(fmpq(q.numerator, q.denominator))


def dec(v):
    """Decimal reading of a number: 11.308 -> 11308/1000."""
    return Fraction(str(v))


# ---------------------------------------------------------------- equilibrium
def equilibrium_float(W, g, d):
    """Damped fixed point iteration, then Newton, in floating point."""
    W, g, d = (np.array(v, float) for v in (W, g, d))
    k = 1 + g / d
    y = 1 / k
    for _ in range(20000):
        s = W @ y
        new = s / (g + k * s)
        if np.max(abs(new - y) / new) < 1e-13:
            break
        y = new
    for _ in range(5):
        G = (1 - k * y) * (W @ y) - g * y
        J = (1 - k * y)[:, None] * W - np.diag(k * (W @ y) + g)
        y = y - np.linalg.solve(J, G)
    return y


def equilibrium_balls(W, g, d, rel=Fraction(1, 10**9), par_radius=None):
    """Rigorous enclosure (x*, y*, z*) by interval Newton N(Y) = m - J(Y)^-1 G(m).

    N(Y) inside Y proves exactly one zero in Y; Y is positive, so it is the
    endemic equilibrium. W, g, d are Fractions, or balls if par_radius is given
    (then the statement holds for every parameter in the box).
    """
    n = len(g)
    wrap = (lambda q: arb(ball(q).mid(), ball(par_radius))) if par_radius else ball
    Wb = [[wrap(v) if v else arb(0) for v in r] for r in W]
    gb, db = [wrap(v) for v in g], [wrap(v) for v in d]
    y0 = equilibrium_float([[float(v) for v in r] for r in W], [float(v) for v in g],
                           [float(v) for v in d])
    m = [ball(Fraction(float(v))) for v in y0]
    for attempt in range(9):
        Y = [arb(v.mid(), (v * ball(rel)).abs_upper()) for v in m]
        k = [1 + gb[i] / db[i] for i in range(n)]
        G = [(1 - k[i] * m[i]) * sum(Wb[i][j] * m[j] for j in range(n)) - gb[i] * m[i]
             for i in range(n)]
        J = arb_mat(n, n, [(1 - k[i] * Y[i]) * Wb[i][j]
                           - ((k[i] * sum(Wb[i][l] * Y[l] for l in range(n)) + gb[i]) if i == j else 0)
                           for i in range(n) for j in range(n)])
        try:
            step = J.solve(arb_mat(n, 1, G))
        except ZeroDivisionError:
            rel = rel * 10
            continue
        N = [m[i] - step[i, 0] for i in range(n)]
        if all(Y[i].contains_interior(N[i]) and N[i] > 0 for i in range(n)):
            if not par_radius:  # quadratic refinement
                for _ in range(6):
                    m2 = [arb(v.mid()) for v in N]
                    G = [(1 - k[i] * m2[i]) * sum(Wb[i][j] * m2[j] for j in range(n))
                         - gb[i] * m2[i] for i in range(n)]
                    J = arb_mat(n, n, [(1 - k[i] * N[i]) * Wb[i][j]
                        - ((k[i] * sum(Wb[i][l] * N[l] for l in range(n)) + gb[i]) if i == j else 0)
                        for i in range(n) for j in range(n)])
                    step = J.solve(arb_mat(n, 1, G))
                    N = [(m2[i] - step[i, 0]).intersection(N[i]) for i in range(n)]
            z = [gb[i] * N[i] / db[i] for i in range(n)]
            x = [1 - N[i] - z[i] for i in range(n)]
            return x, N, z, (Wb, gb, db)
        rel = rel * 10
    return None


def row_balls(par, eq, y, z):
    """The 3n coefficients of V' at one rational state, as balls."""
    (W, g, d), (xs, ys, zs) = par, eq
    n = len(g)
    y, z = [Fraction(v) for v in y], [Fraction(v) for v in z]
    x = [1 - p - q for p, q in zip(y, z)]
    assert min(x) > 0 and min(y) > 0 and min(z) > 0, "state outside the open simplex"
    x, y, z = ([ball(v) for v in t] for t in (x, y, z))
    A, B, C = [], [], []
    for i in range(n):
        inf = x[i] * sum(W[i][j] * y[j] for j in range(n))
        A.append((x[i] - xs[i]) * (d[i] * z[i] - inf))
        B.append((z[i] - zs[i]) * (g[i] * y[i] - d[i] * z[i]))
        C.append((1 - ys[i] / y[i]) * (inf - g[i] * y[i]))
    return A + B + C


def certify_nonneg(W, g, d, states, lam, par_radius=None):
    """True if sum_k lam_k row(s_k) > 0 in all 3n columns: then no a, b, c >= 0
    (not all zero) gives V' <= 0 at all states. Returns (ok, column sums)."""
    e = equilibrium_balls(W, g, d, par_radius=par_radius,
                          rel=Fraction(1, 10**9))
    if e is None or min(Fraction(v) for v in lam) < 0:
        return False, None
    rows = [row_balls(e[3], e[:3], *s) for s in states]
    sums = [sum(ball(l) * r[m] for l, r in zip(lam, rows)) for m in range(3 * len(g))]
    return all(s > 0 for s in sums), sums


def certify_signed(W, g, d, states):
    """3n+1 states whose rows have a strictly positive null combination and full
    rank: then for EVERY w != 0, of any sign, V' > 0 at one of the states."""
    e = equilibrium_balls(W, g, d)
    if e is None:
        return False, None
    n3 = 3 * len(g)
    assert len(states) == n3 + 1
    rows = [row_balls(e[3], e[:3], *s) for s in states]
    rows = [[v / r_scale(r) for v in r] for r in rows]
    M = arb_mat(n3, n3, [rows[k][m] for m in range(n3) for k in range(n3)])
    try:
        lam = M.solve(arb_mat(n3, 1, [-rows[n3][m] for m in range(n3)]))
    except ZeroDivisionError:
        return False, None
    lam = [lam[i, 0] for i in range(n3)]
    return all(v > 0 for v in lam), lam


def r_scale(r):
    return ball(Fraction(max(float(abs(v).mid()) for v in r)))


# -------------------------------------------------- floating point search
class Search:
    """Cutting planes: LP over the weights, L-BFGS (own gradients by differences)
    and random sampling over the states. State code q = (ln y_i, logit z_i/(1-y_i))."""

    def __init__(self, W, g, d, signed=False, seed=0):
        self.W, self.g, self.d = (np.array(v, float) for v in (W, g, d))
        self.n, self.signed = len(self.g), signed
        self.ys = equilibrium_float(W, g, d)
        self.zs = self.g * self.ys / self.d
        self.xs = 1 - self.ys - self.zs
        self.scale = np.r_[1 / self.xs, self.d / (self.xs * self.g), np.ones(self.n)]
        self.rng = np.random.default_rng(seed)
        self.qstar = np.r_[np.log(self.ys), np.log(self.zs / (1 - self.ys - self.zs))]

    def state(self, q):
        y = np.exp(q[..., :self.n])
        return y, (1 - y) / (1 + np.exp(-q[..., self.n:]))

    def rows(self, q):
        y, z = self.state(q)
        x = (1 - y) / (1 + np.exp(q[..., self.n:]))
        inf = x * (y @ self.W.T)
        r = np.concatenate([(x - self.xs) * (self.d * z - inf),
                            (z - self.zs) * (self.g * y - self.d * z),
                            (y - self.ys) * (inf / y - self.g)], axis=-1) * self.scale
        return r / np.linalg.norm(r, axis=-1, keepdims=True)

    def sample(self, m):
        n, r = self.n, self.rng
        kinds = []
        near = self.qstar + r.normal(size=(m, 2 * n)) * 10 ** r.uniform(-2.5, 0.8, (m, 1))
        kinds.append(near)
        low = near.copy()  # common factor down to 1e-13: y -> 0
        low[:, :n] -= r.uniform(0, 30, (m, 1))
        kinds.append(low)
        wide = np.hstack([-r.exponential(6, (m, n)), r.normal(size=(m, n)) * 6])
        kinds.append(wide)
        q = np.vstack(kinds)
        q[:, :n] = np.clip(q[:, :n], -45, -1e-6)
        q[:, n:] = np.clip(q[:, n:], -25, 25)
        return q

    def lp(self, R):
        k = R.shape[1]
        lo = -1 if self.signed else 0
        res = linprog(np.r_[np.zeros(k), -1], A_ub=np.hstack([R, np.ones((len(R), 1))]),
                      b_ub=np.zeros(len(R)), bounds=[(lo, 1)] * k + [(None, None)],
                      A_eq=None if self.signed else np.r_[np.ones(k), 0][None],
                      b_eq=None if self.signed else [1], method="highs-ds")
        return res.x[:-1], res.x[-1], -res.ineqlin.marginals

    def attack(self, w, starts=10, m=6000):
        q = self.sample(m)
        v = self.rows(q) @ w
        parts = np.array_split(np.arange(len(q)), 3)
        pick = np.concatenate([p[np.argsort(-v[p])[:starts]] for p in parts])
        found = [q[pick]]
        bounds = [(-45, -1e-6)] * self.n + [(-25, 25)] * self.n
        eye = np.eye(2 * self.n) * 1e-5
        for q0 in q[pick[::2]]:
            def fun(p):
                vals = self.rows(np.vstack([p, p + eye, p - eye])) @ w
                k = 2 * self.n
                return -vals[0], -(vals[1:k + 1] - vals[k + 1:]) / 2e-5
            res = minimize(fun, q0, jac=True, bounds=bounds, method="L-BFGS-B",
                           options=dict(maxiter=80))
            found.append(res.x[None])
        q = np.vstack(found)
        q = q[np.isfinite(q).all(1)]
        return q, self.rows(q) @ w

    def run(self, iters=40, extra=3, tol=1e-9):
        """('none', states, multipliers) or ('weights', w, margin) or ('open', ...)."""
        Q = self.sample(400)
        last = None
        for _ in range(iters):
            R = self.rows(Q)
            w, t, lam = self.lp(R)
            if t < -tol and not self.signed:
                use = lam > 1e-13
                last = ("none", Q[use], lam[use])
                extra -= 1
                if extra < 0:
                    return last
            if self.signed and abs(t) < 1e-10:
                return "none", Q, None
            q, v = self.attack(w)
            if v.max() <= 0 and t > 0:
                q, v = self.attack(w, starts=60, m=60000)
                if v.max() <= 0:
                    return "weights", w * self.scale, t
            Q = np.vstack([Q, q[v > -t]])
        return last or ("open", None, None)

    def signed_certificate(self, Q, tries=20):
        """3n+1 states with a positive null combination, smallest multiplier as
        large as possible among a few random vertices."""
        R, k, best = self.rows(Q), 3 * self.n, None
        for _ in range(tries):
            res = linprog(self.rng.random(len(R)), A_eq=np.vstack([R.T, np.ones(len(R))]),
                          b_eq=np.r_[np.zeros(k), 1], method="highs-ds")
            if res.status:
                return None
            use = np.argsort(-res.x)[:k + 1]
            if best is None or res.x[use].min() > best[0]:
                best = res.x[use].min(), use
        y, z = self.state(Q[best[1]])
        return [([Fraction(v) for v in a], [Fraction(v) for v in b]) for a, b in zip(y, z)]

    def certificate(self, Q, lam):
        """Exact states and multipliers for the unscaled rows."""
        y, z = self.state(Q)
        x = 1 - y - z
        inf = x * (y @ self.W.T)
        r = np.concatenate([(x - self.xs) * (self.d * z - inf),
                            (z - self.zs) * (self.g * y - self.d * z),
                            (y - self.ys) * (inf / y - self.g)], axis=-1) * self.scale
        lam = lam / np.linalg.norm(r, axis=1)
        return ([([Fraction(v) for v in a], [Fraction(v) for v in b]) for a, b in zip(y, z)],
                [Fraction(v) for v in lam])

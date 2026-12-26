"""Reviewer's program for PR 298 (written without using the code under review).

People of exact age a in [0,85) are described by the shares x(a,t) of the immune states:
    x_t + x_a = (A + l_j(t) B) x,  x(0,t) = x0,   l_j = sum_k K_jk * (mean of c.x over age class k).
Age is discretised by collocation at Radau IIA nodes (s per element, `sub` elements per age class); the
linearised equation then is a matrix  J = L + U V'  (L sparse, U V' of rank = number of age classes) and
ALL its eigenvalues near a set of points on the imaginary axis are computed by shift-invert Arnoldi
(or the whole spectrum by a dense solver).  No characteristic determinant, no root tracking.
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla


def radau(s):
    """nodes, derivative matrix (s x s+1, first column = left end point), quadrature weights on [0,1]"""
    P = np.polynomial.legendre.Legendre
    q = P.basis(s, domain=[0, 1]) - P.basis(s - 1, domain=[0, 1])
    c = np.sort(q.roots().real)
    c[-1] = 1.0
    t = np.r_[0, c]
    D = np.zeros((s, s + 1))
    for j in range(s + 1):
        p = np.poly1d(np.poly(np.delete(t, j)) / np.prod(t[j] - np.delete(t, j)))
        D[:, j] = p.deriv()(c)
    w = np.linalg.solve(np.vander(c, s, increasing=True).T, 1 / np.arange(1, s + 1))
    return c, D, w


# ---- models: list of flows (from, to, rate, needs_force) ; first state is the state at birth
def model(flows, c, birth=0):
    n = len(c)
    A, B = np.zeros((n, n)), np.zeros((n, n))
    for i, j, r, f in flows:
        M = B if f else A
        M[i, i] -= r
        M[j, i] += r
    x0 = np.zeros(n)
    x0[birth] = 1
    return A, B, np.array(c, float), x0


def sirs(dur, imm, lat=0.0, stages=1, boost=None, istages=1, latboost=False):
    """dur, lat in days, imm in years; stages of the immune period; boost: from every stage but the first back to it"""
    f, k = [], 1
    chain = []                                     # (state index, rate out)
    if lat > 0:
        chain.append((k, 365 / lat)); k += 1
    inf = []
    for _ in range(istages):
        inf.append(k); chain.append((k, istages * 365 / dur)); k += 1
    r0 = k
    for _ in range(stages):
        chain.append((k, stages / imm)); k += 1
    f.append((0, chain[0][0], 1, True))
    for (i, r), nxt in zip(chain, [c[0] for c in chain[1:]] + [0]):
        f.append((i, nxt, r, False))
    if boost is not None:
        for m in range(1, stages):
            f.append((r0 + m, r0, boost, True))
    c = np.zeros(k); c[inf] = 1
    return model(f, c)


def repeat(dur, imm, lat, eta, stages=1):
    """S1 E1 I1 R.. S2 E2 I2 ; repeat infections eta times as infectious"""
    e, g = 365 / lat, 365 / dur
    R = list(range(3, 3 + stages)); S2 = 3 + stages
    f = [(0, 1, 1, True), (1, 2, e, False), (2, R[0], g, False)]
    for a, b in zip(R, R[1:] + [S2]):
        f.append((a, b, stages / imm, False))
    f += [(S2, S2 + 1, 1, True), (S2 + 1, S2 + 2, e, False), (S2 + 2, R[0], g, False)]
    c = np.zeros(S2 + 3); c[2] = 1; c[S2 + 2] = eta
    return model(f, c)


def rsv(weeks, d1, d2, d3, s1, s2, s3, r2, r3):
    """M S1 I1 S2 I2 S3 I3 S4 I4 (Pitzer 2015); durations in days"""
    g = [365 / d for d in (d1, d2, d3, d3)]
    s = [1, s1, s2, s3]
    f = [(0, 1, 365 / 7 / weeks, False)]
    for i in range(4):
        f.append((1 + 2 * i, 2 + 2 * i, s[i], True))
        f.append((2 + 2 * i, min(3 + 2 * i, 7), g[i], False))
    c = np.zeros(9); c[[2, 4, 6, 8]] = [1, r2, r3, r3]
    return model(f, c)


class Age:
    def __init__(self, mod, n, width=1.0, s=4, sub=1):
        self.A, self.B, self.c, self.x0 = mod
        self.n, self.m, self.s, self.sub = n, len(self.x0), s, sub
        _, D, w = radau(s)
        self.D, self.w = D / (width / sub), w / sub
        self.ne = n * sub
        m = self.m
        # keep total mass exactly: last state is dropped in the perturbation (it is minus the sum of the others)
        self.T = np.vstack([np.eye(m - 1), -np.ones(m - 1)])
        self.A1, self.B1 = (self.A @ self.T)[:-1], (self.B @ self.T)[:-1]
        self.c1 = self.c @ self.T
        nd = m - 1
        self.nd = nd
        N = self.ne * s * nd
        self.N = N
        De = sp.kron(sp.eye(self.ne), sp.csr_matrix(D[:, 1:] / (width / sub)))
        lo = np.zeros((s, s)); lo[:, -1] = D[:, 0] / (width / sub)
        De = De + sp.kron(sp.diags([np.ones(self.ne - 1)], [-1]), sp.csr_matrix(lo))
        self.Lfix = (-sp.kron(De, sp.eye(nd)) + sp.kron(sp.eye(self.ne * s), sp.csr_matrix(self.A1))).tocsc()
        V = np.zeros((n, sub * s, nd))
        V[:] = (np.tile(self.w, sub)[:, None] * self.c1[None])
        self.V = sp.block_diag([v.reshape(1, -1) for v in V]).tocsr()          # n x N : class means of c.y

    def L(self, lam):
        d = np.repeat(lam, self.sub * self.s)
        return self.Lfix + sp.kron(sp.diags(d), sp.csr_matrix(self.B1), format="csc")

    def profile(self, lam):
        """steady x at all nodes for given force of infection"""
        s, m = self.s, self.m
        M = self.A[None] + lam[:, None, None] * self.B[None]
        big = np.kron(self.D[:, 1:], np.eye(m))[None] - np.einsum("ij,kab->kiajb", np.eye(s), M).reshape(self.n, s * m, s * m)
        F = -np.linalg.solve(big, np.kron(self.D[:, :1], np.eye(m))[None].repeat(self.n, 0))
        out, x = np.empty((self.ne, s, m)), self.x0
        for e in range(self.ne):
            y = (F[e // self.sub] @ x).reshape(s, m)
            out[e], x = y, y[-1]
        return out

    def U(self, X):
        """N x n: response of the equations to a change of the force of infection in each class"""
        z = (X @ self.B.T)[:, :, :-1].reshape(self.n, -1)
        return sp.block_diag([v.reshape(-1, 1) for v in z]).tocsc()

    def prev(self, X):
        return np.einsum("s,ksm,m->k", self.w, X, self.c).reshape(self.n, self.sub).sum(1)

    def G0(self, lam, X):
        return -self.V @ sla.splu(self.L(lam).tocsc()).solve(self.U(X).toarray())

    def r0(self, K):
        z = np.zeros(self.n)
        return np.abs(np.linalg.eigvals(K @ self.G0(z, self.profile(z)))).max()

    def steady(self, K, lam=None, tol=1e-11):
        for start, its in ((lam, 60), (None, 60), (3., 3000)):       # later rows: only if Newton failed
            r = self._steady(K, start, its, tol)
            if r[2]:
                break
        return r

    def _steady(self, K, lam, its, tol):
        if lam is None or np.isscalar(lam):
            lam = np.full(self.n, lam or .3)
            for _ in range(its):
                lam = np.sqrt(lam * np.maximum(K @ self.prev(self.profile(lam)), 1e-250))
        for it in range(80):
            X = self.profile(lam)
            F = lam - K @ self.prev(X)
            r = np.abs(F / lam).max()
            if r < tol:
                return lam, X, True
            J = np.eye(self.n) - K @ self.G0(lam, X)
            st = np.clip(np.linalg.solve(J * lam[None], F), -1, 1)
            t = 1.0
            while t > 1e-3:
                new = lam * np.exp(-t * st)
                if np.abs(1 - K @ self.prev(self.profile(new)) / new).max() < r:
                    break
                t /= 2
            lam = new
        return lam, X, False

    def spectrum(self, K, lam, X, shifts=None, k=3):
        """eigenvalues near the shifts. (L - z)^-1 by sparse LU, U V' by the Woodbury formula."""
        if shifts is None:
            shifts = [.05 + 1j * w for w in (0, .4, .8, 1.2, 1.6, 2, 2.5, 3, 3.5, 4.2, 5, 6, 7.2, 8.6, 10, 12, 15)]
        L, U = self.L(lam).astype(complex), self.U(X) @ sp.csc_matrix(K)
        I, found = sp.eye(self.N, format="csc"), []
        for z in shifts:
            lu = sla.splu((L - z * I).tocsc(), permc_spec="NATURAL", options=dict(SymmetricMode=False))
            W = lu.solve(U.toarray().astype(complex))
            C = np.linalg.inv(np.eye(self.n) + self.V @ W)

            def ap(v):
                u = lu.solve(v.astype(complex).ravel())
                return u - W @ (C @ (self.V @ u))
            op = sla.LinearOperator((self.N, self.N), matvec=ap, dtype=complex)
            v0 = np.random.default_rng(1).normal(size=self.N) + 0j
            try:                                   # an isolated eigenvalue close to z converges at once
                mu = sla.eigs(op, k=k, which="LM", v0=v0, tol=1e-8, ncv=24, maxiter=5, return_eigenvectors=False)
            except sla.ArpackNoConvergence as err:  # nothing isolated nearby: keep what has converged
                mu = np.asarray(err.eigenvalues)
            found.append(z + 1 / mu)
        return np.concatenate(found)

    def full(self, K, lam, X):
        J = self.L(lam).toarray() + self.U(X).toarray() @ K @ self.V.toarray()
        return np.linalg.eigvals(J)


def rightmost(ev, imag=1e-6):
    """largest real part overall, and the eigenvalue with it"""
    return ev[np.argmax(ev.real)]


def solve(mod, C, R0, sus=None, inf=None, width=1.0, s=4, sub=1, shifts=None, k=3, lam=None, full=False):
    n = len(C)
    a = Age(mod, n, width, s, sub)
    K = C.copy()
    if sus is not None: K = K * sus[:, None]
    if inf is not None: K = K * inf[None]
    K = K * (R0 / a.r0(K))
    lam, X, ok = a.steady(K, lam)
    ev = a.full(K, lam, X) if full else a.spectrum(K, lam, X, shifts, k)
    return dict(z=rightmost(ev), ev=ev, lam=lam, ok=ok, K=K, a=a, X=X)

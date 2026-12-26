"""Search for several interior equilibria with two and three groups, own program.

Part A (exact). In u-coordinates u_i = x_i sum_j a_ij u_j, x_i = 1 - (u_1+...+u_i), put
W_ij = a_ij u_j x_i / u_i (rows sum to 1). The equilibrium is degenerate iff det M = 0 with
M = I - W + diag(1/x) L diag(u), L lower triangular of ones. det M is affine in each row of W,
so its extrema over all stochastic W are attained where every row of W is a unit vector.
For n <= 3 all these determinants are expanded symbolically: only nonnegative coefficients
means no degenerate equilibrium and no equilibrium of index -1, for any contacts.
Part B (floating point, a hint only). Random models in Tudor's parameters, many zeros,
Newton from many starts, every third one near I = 0; number of distinct interior equilibria.
usage: small_n.py A | 2 k | 3 k | 4   (k = 0, 1, 2: share of zeros 0, 0.4, 0.7; 4: positive controls)
"""
import itertools, sys
import numpy as np, sympy as sp


def part_a(n):
    u = sp.symbols(f"u1:{n+1}", positive=True)
    s = sp.symbols("s", positive=True)            # s = x_n > 0
    x = [s + sum(u[i + 1:], sp.Integer(0)) for i in range(n)]
    neg = zero = tot = 0
    for f in itertools.product(range(n), repeat=n):
        M = sp.Matrix(n, n, lambda i, j: (x[i] if i == j else 0) - (x[i] if j == f[i] else 0) + (u[j] if j <= i else 0))
        c = sp.Poly(sp.expand(M.det()), *u, s).coeffs()   # row i multiplied by x_i > 0
        tot += 1
        if all(v == 0 for v in c): zero += 1
        elif any(v < 0 for v in c): neg += 1
    print(f"A  n={n}: {tot} extreme cases, with a negative coefficient: {neg}, identically zero: {zero}")


def sample(rng, m, n, pz, near=None):
    lu = lambda lo, hi, sz: np.exp(rng.uniform(np.log(lo), np.log(hi), sz))
    z = lambda a, p: a * (rng.random(a.shape) > p)
    d1 = lu(.01, 2, m)
    mufrac = z(lu(1e-3, .9, (m, n)), pz)             # mu_i = mufrac_i d_i for i < n
    N = np.empty((m, n)); d = np.empty((m, n)); d[:, 0] = d1; N[:, 0] = 1 / d1
    width = lu(1, 60, (m, n))
    for i in range(1, n):
        flow = N[:, i - 1] * d[:, i - 1] * (1 - mufrac[:, i - 1])
        N[:, i] = flow * width[:, i]; d[:, i] = 1 / width[:, i]
    gamma = z(lu(1e-3, 100, (m, n)), pz)
    theta = z(lu(1e-4, 3, (m, n)), .5)
    phi = z(rng.uniform(0, .9, m), .5)
    C = z(lu(1e-3, 3e3, (m, n, n)), pz)
    if near is not None:
        N0, C0, g = near
        d = np.broadcast_to(1 / N0, (m, n)).copy(); N = np.broadcast_to(N0, (m, n)).copy()
        gamma = np.full((m, n), g); theta = np.zeros((m, n)); phi = np.zeros(m)
        C = C0 * np.exp(rng.normal(0, .15, (m, n, n)))
    q = d / (d + theta); Q = (1 - phi)[:, None] * np.cumprod(q, 1)
    w = np.zeros((m, n, n))                          # I_i = sum_k w_ik u_k
    f = d / (d + gamma)
    for i in range(n):
        if i: w[:, i] = f[:, i, None] * w[:, i - 1]
        w[:, i, i] += f[:, i] * Q[:, i] / q[:, i]
    a = (q / d)[:, :, None] * np.einsum("mij,mjk->mik", C, w)
    return a


def solve(rng, a, starts):
    """number of interior equilibria found; models with a zero row have none and are dropped
    (such a group only shortens the chain: the reduced model is of the same form).
    Unknown y_i = log h_i, h_i = (q_i/d_i) J_i > 0; then x_i = prod_{k<=i} 1/(1+h_k), u_i = h_i x_i,
    and (1) reads y_i = log sum_j a_ij u_j. No constraint, no cancellation when x is tiny."""
    m, n, _ = a.shape
    a = a[a.sum(2).min(1) > 0]; m = len(a)
    sols = np.full((m, starts, n), np.nan)
    L = np.tril(np.ones((n, n))); E = np.eye(n)
    for s in range(starts):
        z0 = rng.uniform(-14, 10, (m, n)) if s % 3 else rng.uniform(-22, -6, (m, n))   # every third start near 0
        act = np.arange(m)
        for it in range(80):
            aa = a[act]
            sg = 1 / (1 + np.exp(-z0))
            u = np.exp(z0 - np.cumsum(np.logaddexp(0, z0), 1))
            Au = np.einsum("mij,mj->mi", aa, u)
            g = z0 - np.log(Au)
            W = aa * u[:, None, :] / Au[:, :, None]
            M = E - W @ (E - L * sg[:, None, :])
            bad = ~(np.isfinite(M).all((1, 2)) & np.isfinite(g).all(1)) | (np.abs(np.linalg.det(np.nan_to_num(M))) < 1e-200)
            M[bad] = E; g[bad] = 1.
            st = np.linalg.solve(M, g[..., None])[..., 0]
            st *= np.minimum(1, 3 / np.maximum(np.abs(st).max(1, keepdims=True), 1e-300))
            z0 = np.clip(z0 - st, -60, 60)
            done = np.abs(st).max(1) < 1e-9
            fin = done & (z0.min(1) > -45)
            sols[act[fin], s] = z0[fin]
            act, z0 = act[~done], z0[~done]
            if not len(act): break
    cnt = np.zeros(m, int)
    for i in range(starts):                           # count starts whose limit is new
        new = ~np.isnan(sols[:, i, 0])
        for j in range(i):
            new &= ~(np.abs(sols[:, i] - sols[:, j]).max(1) <= 1e-4)
        cnt += new
    rad = np.abs(np.linalg.eigvals(a)).max(1)         # threshold quantity of (1)
    irr = (np.linalg.matrix_power((a > 0) + E, n) > 0).all((1, 2))
    return cnt, rad, irr


def report(tag, res):
    c, rad, irr = res
    print(f"B  {tag}: {len(c)} models, equilibria found: " + ", ".join(f"{k}: {v}" for k, v in enumerate(np.bincount(c)))
          + f" | irreducible and above threshold: {(irr & (rad > 1)).sum()}, of these none found: {(irr & (rad > 1) & (c == 0)).sum()}", flush=True)


if __name__ == "__main__":
    np.seterr(all="ignore")
    part = sys.argv[1]
    if part == "A":
        for n in (1, 2, 3, 4): part_a(n)
    elif part in ("2", "3"):
        n, zi = int(part), int(sys.argv[2]); pz = (0., .4, .7)[zi]
        rng = np.random.default_rng([20261226, n, zi])
        report(f"n={n}, zero share {pz}", solve(rng, sample(rng, {2: 20000, 3: 40000}[n], n, pz), 15))
    else:
        rng = np.random.default_rng([20261226, 4])
        N0 = np.array([15., 10, 35, 15]); C0 = np.zeros((4, 4))
        for i, j, v in ((0, 3, 104), (1, 1, 52), (2, 1, 130), (3, 3, 156)): C0[i, j] = v * N0[j] / N0[i]
        report("positive control, n=4 around example 1", solve(rng, sample(rng, 2000, 4, 0, (N0, C0, 26.)), 15))
        report("positive control, n=4 blind", solve(rng, sample(rng, 40000, 4, .6), 15))

"""Reviewer's own checks for Theorem 1 (status-based model).

1. the quadratic form x'PDx on random and extreme states inside (W): smallest scaled eigenvalue must stay positive
2. exactly one saturated equilibrium, corners s = 0 and s = 1, thresholds exactly 1
3. simulation of exclusion cases (the author's runs only cover coexistence), inside and outside (W), and s = 0
4. directed search for an unstable coexistence equilibrium outside (W)
"""
import numpy as np
from numba import njit, prange

rng = np.random.default_rng(305)
lu = lambda a, b, n: np.exp(rng.uniform(np.log(a), np.log(b), n))


def draw(n):
    g = np.column_stack([np.ones(n), lu(.1, 10, n)])
    w = np.column_stack([lu(1e-3, 3, n), lu(1e-3, 3, n)])
    m = np.where(rng.random(n) < .5, 0, lu(1e-4, .1, n))
    w[(m > 0) & (rng.random(n) < .3)] = 0
    c = rng.integers(0, 4, (n, 2))
    u = rng.random((n, 2))
    s = np.where(c == 0, 1, np.where(c == 1, 1-1e-3*u, u))        # s[:,0]=s12, s[:,1]=s21
    s[(w.sum(1) == 0) & (s.prod(1) == 1)] = .999                  # the excluded case
    R = 1+lu(.02, 20, 2*n).reshape(n, 2)
    return R, g, w, m, s


def equilibria(R, g, w, m, s):
    """saturated equilibrium by cases; returns I*, S*, and how many of the three candidate cases apply"""
    G, o = g+m[:, None], w+m[:, None]
    b = R*G
    alone = np.where(R > 1, o*(1-1/R)/(G+w), 0)
    S2in1 = o[:, 1]/(o[:, 1]+s[:, 0]*b[:, 0]*alone[:, 0])
    S1in2 = o[:, 0]/(o[:, 0]+s[:, 1]*b[:, 1]*alone[:, 1])
    inv2, inv1 = R[:, 1]*S2in1, R[:, 0]*S1in2
    A, B_ = (G+w)[:, 0], (G+w)[:, 1]
    c, d = s[:, 1]*b[:, 1]/R[:, 0], s[:, 0]*b[:, 0]/R[:, 1]
    r1, r2 = o[:, 0]*(1-1/R[:, 0]), o[:, 1]*(1-1/R[:, 1])
    det = A*B_-c*d
    y1, y2 = (r1*B_-c*r2)/det, (A*r2-d*r1)/det
    both, only1, only2 = (y1 > 0) & (y2 > 0), inv2 <= 1, inv1 <= 1
    I = np.where(both[:, None], np.column_stack([y1, y2]),
                 np.where(only1[:, None], np.column_stack([alone[:, 0], 0*y1]), np.column_stack([0*y1, alone[:, 1]])))
    S = np.where(both[:, None], 1/R, np.where(only1[:, None], np.column_stack([1/R[:, 0], S2in1]), np.column_stack([S1in2, 1/R[:, 1]])))
    return b, I, S, both.astype(int)+only1+only2, inv1, inv2, det


def inside(w, m, s):
    r = (w[:, 0]+m)/(w[:, 1]+m)
    return 4*r/(1+r)**2 >= s.prod(1)


@njit(parallel=True, cache=True)
def simulate(z0, b, g, w, m, s, T, h):
    n = len(z0); out = z0.copy(); mid = np.empty((n, 2))
    for i in prange(n):
        z = z0[i].copy(); N = int(T[i]/h[i]); k = np.empty((4, 4))
        for t in range(N):
            for r in range(4):
                y = z if r == 0 else z+h[i]*(1. if r == 3 else .5)*k[r-1]
                I1, I2 = np.exp(y[2]), np.exp(y[3])
                k[r, 0] = m[i]*(1-y[0])+w[i, 0]*(1-y[0]-I1)-b[i, 0]*I1*y[0]-s[i, 1]*b[i, 1]*I2*y[0]
                k[r, 1] = m[i]*(1-y[1])+w[i, 1]*(1-y[1]-I2)-b[i, 1]*I2*y[1]-s[i, 0]*b[i, 0]*I1*y[1]
                k[r, 2] = b[i, 0]*y[0]-g[i, 0]-m[i]
                k[r, 3] = b[i, 1]*y[1]-g[i, 1]-m[i]
            z += h[i]/6*(k[0]+2*k[1]+2*k[2]+k[3])
            if t == N//2: mid[i] = z[2:]
        out[i] = z
    return out, mid


# 1
R, g, w, m, s = draw(400000)
b, I, S, cnt, i1, i2, det = equilibria(R, g, w, m, s)
ins = inside(w, m, s)
print("candidate equilibria per draw:", np.unique(cnt, return_counts=True), "smallest determinant", det.min())
worst = np.inf
for k in range(6):
    x = rng.dirichlet([.3, .3, .3], len(R)) if k < 4 else np.column_stack([lu(1e-8, 1, len(R)), lu(1e-8, 1, len(R))])
    J = np.minimum(x[:, :2], 1)                        # any I in [0,1]^2, larger than the state space
    D1 = m+w[:, 0]+b[:, 0]*J[:, 0]+s[:, 1]*b[:, 1]*J[:, 1]
    D2 = m+w[:, 1]+b[:, 1]*J[:, 1]+s[:, 0]*b[:, 0]*J[:, 0]
    q = s.prod(1)*b[:, 0]*S[:, 0]*b[:, 1]*S[:, 1]/((w[:, 0]+b[:, 0]*S[:, 0])*(w[:, 1]+b[:, 1]*S[:, 1]))
    marg = 4*D1*D2/(D1+D2)**2-q
    worst = min(worst, marg[ins].min())
print(f"inside (W): {ins.sum()} draws x 6 states, smallest margin 4D1D2/(D1+D2)^2 - q = {worst:.3g}; "
      f"outside (W) the form fails for {np.mean(marg[~ins] < 0):.1%} of the last states")
# 3
for name in ("exclusion, inside (W)", "exclusion, outside (W)", "exclusion, a protection = 0", "coexistence, outside (W)"):
    R, g, w, m, s = draw(60000)
    if name.endswith("0"):
        s[np.arange(len(s)), rng.integers(0, 2, len(s))] = 0
    b, I, S, cnt, i1, i2, det = equilibria(R, g, w, m, s)
    ins, both = inside(w, m, s), I.min(1) > 0
    margin = np.where(both, np.minimum(i1, i2)-1, 1-np.minimum(i1, i2))
    ok = (R.max(1) < 12) & (margin > .02) & (w.min(1)+m > 4e-3) & (g[:, 1] < 5) & (I.max(1) > 1e-4)
    ok &= ~both if name.startswith("excl") else both
    ok &= ins if "inside" in name else (~ins if "outside" in name else True)
    j = np.where(ok)[0][:400]
    n = len(j)
    y0 = np.column_stack([lu(1e-6, .5, n), lu(1e-6, .5, n)])
    s0 = rng.random((n, 2))*(1-y0)
    z, mid = simulate(np.column_stack([s0, np.log(y0)]), b[j], g[j], w[j], m[j], s[j], np.full(n, 8000.),
                      .3/(b[j].sum(1)+g[j].sum(1)))
    err = np.abs(z[:, :2]-S[j]).max(1)+np.abs(np.exp(z[:, 2:])-I[j]).max(1)
    late = err > 1e-3
    print(f"{name}: runs {n}, arrived {n-late.sum()}, not yet arrived {late.sum()}"
          + (f", error at these {np.round(err[late][:6], 3)}, log I {np.round(z[late][:4, 2:], 1).tolist()}" if late.any() else ""))
# 4
best = (-np.inf,)
R, g, w, m, s = draw(300000)
w = np.column_stack([lu(1e-6, 100, len(R)), lu(1e-6, 100, len(R))]); m[:] = 0
R = 1+lu(1e-3, 1e4, 2*len(R)).reshape(-1, 2)
b, I, S, cnt, *_ = equilibria(R, g, w, m, s)
o = (I.min(1) > 0) & ~inside(w, m, s)
b, I, S, g, w, s = b[o], I[o], S[o], g[o], w[o], s[o]
a1 = w[:, 0]+b[:, 0]*I[:, 0]+s[:, 1]*b[:, 1]*I[:, 1]; a2 = w[:, 1]+b[:, 1]*I[:, 1]+s[:, 0]*b[:, 0]*I[:, 0]
p1, p2 = (w[:, 0]+b[:, 0]*S[:, 0])*b[:, 0]*I[:, 0], (w[:, 1]+b[:, 1]*S[:, 1])*b[:, 1]*I[:, 1]
c = s.prod(1)*b[:, 0]*b[:, 1]*S.prod(1)*b[:, 0]*b[:, 1]*I.prod(1)
A3, A2, A1, A0 = a1+a2, a1*a2+p1+p2, a2*p1+a1*p2, p1*p2-c
H = A1*A2*A3-A3**2*A0-A1**2
print(f"outside (W), {o.sum()} coexistence equilibria with extreme rates: smallest scaled Hurwitz determinant {np.min(H/(A1*A2*A3)):.3g}, smallest A0/(p1 p2) {np.min(A0/(p1*p2)):.3g}")

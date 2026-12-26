"""Independent rigorous proof of the periodic wave in example A (review of pull request 333).  Not derived from the author's program.
Unknowns: the frequency w AND the real cos/sin coefficients of n (the author keeps w as a parameter and uses an extra unknown
and a sign change).  Newton-Kantorovich on X = R x l^1 (sum norm on real cos/sin coefficients, a Banach algebra):
    G(w,n) = (b_1, n - S.F),  S = 1 - P6 n,  F = 2 P1 n,  P_L n (t) = int_{t-L}^t n,  t scaled by w.
If |A G(x)| + (Z1 + Z2 r) r < r and Z1 + Z2 r < 1 there is exactly one zero within r of the approximation x; it is real by
construction.  P_L acts on mode k as m = (1-e^{-ikwL})/(ikw); on cos/sin coefficients its norm is <= sqrt2 |m|, |m| <= L,
|dm/dw| <= 2L/w, |d2m/dw2| <= k^2 L^3/3, and sqrt2|m| can be replaced by (1+sqrt2)/(kw)."""
import numpy as np
from flint import arb, acb, acb_poly, arb_mat, ctx, fmpq
from simulate import run
ctx.prec = 160
K = 64; r2 = arb(2).sqrt()
up = lambda x: arb(x.upper()) if isinstance(x, arb) else arb(x)
def amax(l):
    m = arb(0)
    for x in l:
        x = arb(x.upper())
        if x > m: m = x
    return m
# a real trigonometric polynomial of degree d: complex list c[0..2d], c[d+k] = coefficient of e^{ikt}
def mk(a0, a, b):
    d = len(a); c = [acb(0)] * (2 * d + 1); c[d] = acb(a0)
    for k in range(1, d + 1): c[d + k] = acb(a[k - 1], -b[k - 1]) / 2; c[d - k] = acb(a[k - 1], b[k - 1]) / 2
    return c
def deg(c): return (len(c) - 1) // 2
def mul(c, e): 
    p = acb_poly(c) * acb_poly(e); n = len(c) + len(e) - 1
    return [p[i] for i in range(n)]
def add(c, e, s=1):
    d = max(deg(c), deg(e)); out = [acb(0)] * (2 * d + 1)
    for i, x in enumerate(c): out[d - deg(c) + i] += x
    for i, x in enumerate(e): out[d - deg(e) + i] += s * x
    return out
def coef(c):                      # -> [a0, a1, b1, a2, b2, ...]
    d = deg(c); o = [c[d].real]
    for k in range(1, d + 1): o += [2 * c[d + k].real, -2 * c[d + k].imag]
    return o
def norm(c): return up(sum((abs(x) for x in coef(c)), arb(0)))
def mult(w, L, k):
    if k == 0: return acb(L)
    return (1 - (acb(0, -k * L) * w).exp()) / (acb(0, k) * w)
def dmult(w, L, k):
    if k == 0: return acb(0)
    return L * (acb(0, -k * L) * w).exp() / w - mult(w, L, k) / w
def P(w, L, c, f=mult):
    d = deg(c); return [f(w, L, i - d) * x if not (x.real == 0 and x.imag == 0) else x for i, x in enumerate(c)]
sc = lambda c, s: [s * x for x in c]
one = [acb(1)]
def SF(w, c): return add(one, P(w, 6, c), -1), sc(P(w, 1, c), 2)
def G(w, c):
    S, F = SF(w, c); g = coef(add(c, mul(S, F), -1)); return [coef(c)[2]] + g
def col_w(w, c, S, F):
    return [arb(0)] + coef(sc(add(mul(sc(P(w, 6, c, dmult), -1), F), mul(S, sc(P(w, 1, c, dmult), 2))), -1))
def col_mode(w, S, F, idx):       # idx in the list [a0,a1,b1,...]
    k = (idx + 1) // 2; h = [acb(0)] * (2 * k + 1)
    if k == 0: h[0] = acb(1)
    elif idx % 2: h[0] = h[2 * k] = acb(fmpq(1, 2))
    else: h[2 * k] = acb(0, fmpq(-1, 2)); h[0] = acb(0, fmpq(1, 2))
    g = add(add(h, mul(P(w, 6, h), F)), mul(S, sc(P(w, 1, h), 2)), -1)
    return [arb(1 if idx == 2 else 0)] + coef(g)
fl = lambda l: np.array([float(x.mid()) for x in l])
def pad(v, n): return np.concatenate([v, np.zeros(max(0, n - len(v)))])[:n]
def unpack(x): return x[0], mk(x[1], x[2::2], x[3::2])
def jac(x):
    w, c = unpack(x); S, F = SF(w, c); n = 2 * K + 2
    return np.array([pad(fl(col_w(w, c, S, F)), n)] + [pad(fl(col_mode(w, S, F, i)), n) for i in range(2 * K + 1)]).T
def start():
    t, F = run("A", .5, lambda v: np.ones_like(v), T=300., dt=.01)
    m = 1 / 6; i = np.where((F[:-1] < m) & (F[1:] >= m))[0]; z = t[i] + (m - F[i]) / (F[i + 1] - F[i]) * .01
    T = (z[-1] - z[-6]) / 5; N = 512
    s = z[-6] + np.arange(N) * T / N; f = np.interp(s, t, F); fh = np.fft.fft(f) / N; w = 2 * np.pi / T
    c = np.array([fh[k] / 2 / (1 if k == 0 else (1 - np.exp(-1j * k * w)) / (1j * k * w)) for k in range(K + 1)])
    c[30:] = 0
    c *= np.exp(-1j * np.arange(K + 1) * np.angle(c[1]))        # shift in time: b_1 = 0
    x = [w, c[0].real]
    for k in range(1, K + 1): x += [2 * c[k].real, -2 * c[k].imag]
    return [arb(v) for v in x]
def main():
    x = start(); n = 2 * K + 2
    for it in range(14):
        g = G(*unpack(x)); 
        if it < 6: Ai = np.linalg.inv(jac(x))
        gg = arb_mat([[y.mid()] for y in g[:n]])
        d = arb_mat(Ai.tolist()) * gg
        x = [(x[i] - d[i, 0]).mid() for i in range(n)]
        print("newton step %.1e" % float(sum(abs(d[i, 0]) for i in range(n)).mid()))
    w, c = unpack(x); S, F = SF(w, c)
    AA = arb_mat(Ai.tolist()); assert AA.nrows() == n
    def app(g):                                   # norm of A g
        g = g + [arb(0)] * max(0, n - len(g)); t = AA * arb_mat([[y] for y in g[:n]])
        return [t[i, 0] for i in range(n)] + g[n:]
    nn = lambda l: up(sum((abs(y) for y in l), arb(0)))
    Y = nn(app(G(w, c)))
    cols = [col_w(w, c, S, F)] + [col_mode(w, S, F, i) for i in range(4 * K + 1)]      # modes up to 2K one by one
    Z = []
    for j, g in enumerate(cols):
        g = g + [arb(0)] * max(0, j + 1 - len(g)); v = app(g); v = v + [arb(0)] * max(0, j + 1 - len(v)); v[j] -= 1; Z.append(nn(v))
    nF, nS = norm(F), norm(S)
    tail = up((1 + r2) / ((2 * K + 1) * w) * (nF + 2 * nS))
    Z1 = amax(Z + [tail])
    nA = amax([nn([AA[i, j] for i in range(n)]) for j in range(n)] + [arb(1)])
    R = arb("1e-20"); wm = w - R
    D2 = up(sum((((i + 1) // 2)**2 * abs(y) for i, y in enumerate(coef(c))), arb(0))); nc = norm(c)
    p = lambda L: r2 * L
    d = lambda L: 2 * r2 * L / wm
    e = lambda L: d(L) + r2 * arb(L)**3 / 3 * D2
    gL = lambda L: p(L) + d(L) * nc
    P1c, dP6, dP1 = norm(P(w, 1, c)), norm(P(w, 6, c, dmult)), norm(P(w, 1, c, dmult))
    v1 = 2 * (e(6) * (P1c + gL(1) * R) + dP6 * gL(1)) + 2 * (gL(6) * (dP1 + e(1) * R) + nS * e(1))
    v2 = 2 * (d(6) * (P1c + gL(1) * R) + p(6) * gL(1)) + 2 * (gL(6) * p(1) + nS * d(1))
    Z2 = up(nA * amax([v1, v2]))
    print("K=%d  Y <= %.2e  Z1 <= %.4f (tail %.4f)  |A| <= %.1f  Z2 <= %.2e" % (K, float(Y), float(Z1), float(tail), float(nA), float(Z2)))
    r = up(Y / (1 - Z1) * 2)
    assert r < R and Z1 + Z2 * r < 1 and Y + (Z1 + Z2 * r) * r < r
    print("PROVED: exactly one wave within r = %.1e of the approximation" % float(r))
    W = arb(w.mid(), r.upper()); print("frequency", W.str(20), "  period", (2 * arb.pi() / W).str(20))
    a1 = coef(c)[1]; assert abs(a1) > r; print("coefficient of cos(w t) in n: %.8f, not zero, so the wave is not constant" % float(a1.mid()))
    # range of S and F: values at M points plus slope times half the distance plus the error of the approximation
    M = 6000; out = []
    for f, L, k0 in ((S, 6, 1), (F, 1, 2)):
        cf = coef(f); sl = up(sum((((i + 1) // 2) * abs(y) for i, y in enumerate(cf)), arb(0)))
        err = sl * arb.pi() / M + k0 * gL(L) * r; d_ = deg(f); vals = []
        q = acb_poly(f[d_:])
        for j in range(M):
            z = (acb(0, 2) * arb.pi() * j / M).exp(); vals.append((2 * q(z) - q[0]).real)
        out.append((min(float((v - err).lower()) for v in vals), max(float((v + err).upper()) for v in vals)))
    print("S in [%.4f, %.4f], F in [%.5f, %.4f]" % (*out[0], *out[1])); assert out[0][0] > 0 and out[1][0] > 0
if __name__ == "__main__": main()

"""Computer-assisted proof of a periodic wave in example A (infectivity 2 on [0,1), immune until age 6, R0 = 2):

    B(t) = S(t) F(t),   S(t) = 1 - int_{t-6}^t B,   F(t) = 2 int_{t-1}^t B,   all positive, B not constant.

Fourier coefficients c = (c_k) in l^1(Z), frequency w.  Zero of  G_w(eta, c) = (c_1 - c_{-1},  c - N_w(c) - eta v)
with N_w(c) = (e_0 - P6 c) * (2 P1 c),  (P_L c)_k = c_k int_0^L exp(-i k w u) du.  The number eta is an auxiliary unknown:
for every w in [w-, w+] a contraction gives exactly one zero (eta(w), c(w)) near the approximation, it depends
continuously on w, and eta(w-) < 0 < eta(w+) (or reversed), so eta(w) = 0 for some w. See BEWEIS.md, section 5."""
import numpy as np
from flint import arb, acb, acb_mat, fmpq, ctx

ctx.prec = 128
K = 32
ks = np.arange(-K, K + 1)


def start():
    """rough simulation, gives a starting value for Newton"""
    dt, n6 = .02, 300
    n = 30000; B = np.zeros(n); C = np.zeros(n + 1)
    B[:n6] = (1 + .1 * np.sin(np.arange(n6) * .1)) / 12; C[1:n6 + 1] = np.cumsum(B[:n6]) * dt
    for i in range(n6, n):
        b = B[i - 1]
        for _ in range(3):
            b = (1 - (C[i] - C[i - n6] + (b - B[i - n6]) * dt / 2)) * 2 * (C[i] - C[i - 50] + (b - B[i - 50]) * dt / 2)
        B[i] = b; C[i + 1] = C[i] + b * dt
    x = B[-3000:]; pk = [i for i in range(1, len(x) - 1) if x[i - 1] < x[i] >= x[i + 1]]
    P = np.diff(pk).mean() * dt; m = round(P / dt); s = x[pk[0]:pk[0] + m]; t = np.arange(m) * dt
    return 2 * np.pi / P, np.array([(s * np.exp(-2j * np.pi * k * t / P)).mean() if abs(k) < 9 else 0 for k in ks])


def mu(L, w, k):
    return L + 0j if k == 0 else (1 - np.exp(-1j * k * w * L)) / (1j * k * w)


def nl(c, w):
    S = -np.array([mu(6, w, k) for k in ks]) * c; S[K] += 1
    F = 2 * np.array([mu(1, w, k) for k in ks]) * c
    return S, F, np.convolve(S, F)


def jac(c, w, v):
    S, F, _ = nl(c, w); J = np.zeros((2 * K + 2, 2 * K + 2), complex)
    J[0, 1 + K + 1] = 1; J[0, 1 + K - 1] = -1; J[1:, 0] = -v
    for j in range(2 * K + 1):
        k = ks[j]
        for i in range(2 * K + 1):
            d = i - j + K
            if 0 <= d <= 2 * K:
                J[i + 1, j + 1] = mu(6, w, k) * F[d] - 2 * mu(1, w, k) * S[d]
        J[j + 1, j + 1] += 1
    return J


def newton(w, eta, c, v):
    for _ in range(8):
        g = np.concatenate([[c[K + 1] - c[K - 1]], c - nl(c, w)[2][K:3 * K + 1] - eta * v])
        d = np.linalg.solve(jac(c, w, v), g); eta = (eta - d[0]).real; c = c - d[1:]
        c = (c + np.conj(c[::-1])) / 2
    return eta, c


def bmu(L, w, k):
    return acb(L) if k == 0 else (1 - acb(0, -int(k) * w * L).exp()) / acb(0, int(k) * w)


def up(x):
    return arb(x.upper())


def prove(w, eta, c, v, A):
    """w: ball. Returns a radius r (arb) such that for every w in the ball there is exactly one zero within r."""
    n = 2 * K + 1
    cb = [acb(z) for z in c]; vb = [acb(z) for z in v]; Ab = acb_mat([[acb(z) for z in row] for row in A])
    S = [-bmu(6, w, k) * z for k, z in zip(ks, cb)]; S[K] += 1
    F = [2 * bmu(1, w, k) * z for k, z in zip(ks, cb)]
    ab = lambda L: up(sum((up(abs(z)) for z in L), arb(0)))

    def applyA(col):                                   # col = dict: 'p' scalar, k -> coefficient; returns list of images
        x = acb_mat([[col.get('p', acb(0))]] + [[col.get(int(k), acb(0))] for k in ks]); y = Ab * x
        return [y[i, 0] for i in range(n + 1)], [z for k, z in col.items() if k != 'p' and abs(k) > K]
    # residual
    g = {'p': cb[K + 1] - cb[K - 1]}
    for m in range(-2 * K, 2 * K + 1):
        s = acb(0)
        for a in range(max(-K, m - K), min(K, m + K) + 1): s += S[a + K] * F[m - a + K]
        g[m] = (cb[m + K] - acb(eta) * vb[m + K] if abs(m) <= K else acb(0)) - s
    h, t = applyA(g); Y = up(ab(h) + ab(t))
    # I - A DG, column by column
    h, _ = applyA({int(k): -z for k, z in zip(ks, vb)}); h[0] -= 1; Z1 = ab(h)
    for j in range(-2 * K, 2 * K + 1):
        col = {'p': acb((j == 1) - (j == -1))}; m6, m1 = bmu(6, w, j), 2 * bmu(1, w, j)
        for d in range(-K, K + 1): col[j + d] = m6 * F[d + K] - m1 * S[d + K]
        col[j] += 1
        h, t = applyA(col)
        if abs(j) <= K: h[j + K + 1] -= 1; val = ab(h) + ab(t)
        else:
            t = [z - 1 if k == j else z for k, z in col.items() if k != 'p' and abs(k) > K]; val = ab(h) + ab(t)
        Z1 = up(Z1.max(up(val)))
    tail = up(2 * (ab(F) + 2 * ab(S)) / ((2 * K + 1) * arb(w.lower()))); Z1 = up(Z1.max(tail))
    nA = arb(1)
    for j in range(n + 1): nA = up(nA.max(ab([Ab[i, j] for i in range(n + 1)])))
    Z2 = up(24 * nA)
    r = up(Y * 2 / (1 - Z1))
    assert Z1 < 1 and Y + Z1 * r + Z2 * r * r / 2 < r and Z1 + Z2 * r < 1
    print("   Y <= %.2e, Z1 <= %.3f (tail %.3f), |A| <= %.1f, radius r = %.2e" % (float(Y), float(Z1), float(tail), float(nA), float(r)))
    return r


def positive(w, c, r, pieces=1500):
    """lower bounds of S and F on a full period, upper/lower bound of B"""
    cb = [acb(z) for z in c]; T = 2 * arb.pi() / w
    S = [-bmu(6, w, k) * z for k, z in zip(ks, cb)]; S[K] += 1
    F = [2 * bmu(1, w, k) * z for k, z in zip(ks, cb)]
    lo = [arb(9)] * 2; hi = [arb(-9)] * 2
    for i in range(pieces):
        ph = 2 * arb.pi() * (arb(fmpq(2 * i + 1, 2 * pieces)) + arb(0, .5 / pieces))
        e = [acb(0, int(k) * ph).exp() for k in ks]
        for n, (X, L) in enumerate(((S, 6), (F, 2))):
            y = sum((a * b for a, b in zip(X, e)), acb(0)).real + arb(0, up(L * r))
            lo[n] = arb(lo[n].min(arb(y.lower())).lower()); hi[n] = arb(hi[n].max(arb(y.upper())).upper())
    return lo, hi, T


if __name__ == "__main__":
    w0, c = start(); h = 1e-6
    v = np.exp(-abs(ks) / 3.) * 0j
    N = lambda w: nl(c, w)[2][K:3 * K + 1]
    v = (N(w0 + h) - N(w0 - h)) / (2 * h); v = (v + np.conj(v[::-1])) / 2
    # Newton for (w, c) with eta = 0: use eta as a function of w, secant steps
    w1, w2 = w0, w0 + 1e-3; e1, c1 = newton(w1, 0., c, v)
    for _ in range(12):
        e2, c2 = newton(w2, e1, c1, v)
        if abs(e2 - e1) < 1e-15: break
        w1, w2, e1, c1 = w2, w2 - e2 * (w2 - w1) / (e2 - e1), e2, c2
    w0, c = w2, c2; delta = 1e-9
    A = np.linalg.inv(jac(c, w0, v))
    print("approximate frequency %.15f, period %.12f" % (w0, 2 * np.pi / w0))
    print("uniform contraction for all w in [w0 - 1e-9, w0 + 1e-9]:")
    r = prove(arb(w0, 1.0000001 * delta), 0., c, v, A)
    sg = []
    for s in (-1, 1):
        w = w0 + s * delta; e, d = newton(w, 0., c, v)
        print("end point %+d: eta = %.3e" % (s, e))
        q = prove(arb(w), e, d, v, A); assert abs(arb(e)) > q
        assert abs(e) + abs(d - c).sum() + float(q) < float(r)        # same zero as in the uniform contraction
        sg.append(np.sign(e))
    assert sg[0] * sg[1] < 0
    print("eta changes sign: a true wave exists.")
    lo, hi, T = positive(arb(w0, 1.0000001 * delta), c, r)
    print("period in", T.str(8), " |c_1| >=", float((abs(acb(c[K + 1])) - r).lower()))
    print("S between %.6f and %.6f, F between %.6f and %.6f (outer bounds); equilibrium S* = 1/2, F* = 1/6" % (float(lo[0]), float(hi[0]), float(lo[1]), float(hi[1])))
    assert lo[0] > 0 and lo[1] > 0

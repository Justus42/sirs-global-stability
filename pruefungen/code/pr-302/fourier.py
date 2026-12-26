"""Existence and stability of the periodic orbit, by Fourier series.

  1. Existence: unknowns are omega and all Fourier coefficients a_k in C^6, k in Z.
     y(t) = sum a_k exp(i omega k t).  Newton-Kantorovich in weighted l^1.  No time stepping.
  2. Stability: fundamental matrix of the variational equation along that series,
     piecewise polynomials with an a-posteriori defect bound (no a-priori enclosure),
     then deflation of the trivial multiplier and Gershgorin discs.

usage: python fourier.py EXAMPLE [N] [control]
"""
import sys, time
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
from scipy.linalg import schur
from flint import acb, acb_mat, acb_poly, arb, arb_mat, ctx, fmpq
from model import tudor

ctx.prec = 200
ex = int(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 110
control = "control" in sys.argv
c, L, Q, E = tudor(ex)
q2 = lambda x: arb(fmpq(x.numerator, x.denominator))
cA, LA, QA = [q2(x) for x in c], [[q2(x) for x in r] for r in L], [(r, a, b, q2(k)) for r, a, b, k in Q]
cf, Lf, Qf = np.array(c, float), np.array(L, float), [(r, a, b, float(k)) for r, a, b, k in Q]
up = lambda x: arb(x.abs_upper())                      # rigorous upper bound, exact number
fl = lambda x: float(x.mid())
dot = lambda u, v: sum((x * y for x, y in zip(u, v)), acb(0))


def f(t, y):
    d = cf + Lf @ y
    for r, a, b, k in Qf:
        d[r] += k * y[a] * y[b]
    return d


# ---------- floating point guess ----------
def shoot(z):
    y0 = np.r_[z[:5], 1.0]
    s = solve_ivp(f, (0, z[5]), y0, method="DOP853", rtol=1e-12, atol=1e-13)
    return s.y[:, -1] - y0


ev = lambda t, y: y[5] - 1
ev.direction = 1
s = solve_ivp(f, (0, 25), [1.5, 1.6, 1.6, 1, 1, 1.0], method="DOP853", rtol=1e-10, atol=1e-12, events=ev)
z = fsolve(shoot, np.r_[s.y_events[0][-1][:5], np.diff(s.t_events[0])[-1]], xtol=1e-12)
T0 = z[5]
print(f"example {ex}, N = {N}; float guess y(0) = {z[:5]}, T = {T0:.12f}, residual {abs(shoot(z)).max():.1e}")
m = 1024
Y = solve_ivp(f, (0, T0), np.r_[z[:5], 1], method="DOP853", rtol=1e-13, atol=1e-14,
              t_eval=np.arange(m) * T0 / m).y
ah = np.fft.fft(Y, axis=1) / m
af = np.array([ah[:, k % m] for k in range(-N, N + 1)])               # af[k+N][comp]
af[abs(np.arange(-N, N + 1)) > 60] = 0
om = 2 * np.pi / T0
dim = 6 * (2 * N + 1) + 1                                             # index 0 = omega
idx = lambda k, i: 1 + 6 * (k + N) + i


# ---------- derivative of G at (omega, a): column blocks ----------
def cols(a, zero, QQ):
    """multiplication operators: entry (k, r), (k', j) of DG is conv[r, j, k - k']"""
    W = {}
    for r, p, s_, q in QQ:
        W.setdefault((r, p), []).append((q, s_))
        W.setdefault((r, s_), []).append((q, p))
    conv = {}
    for (r, j), l in W.items():
        for d in range(-N, N + 1):
            conv[r, j, d] = sum((q * a[d + N][o] for q, o in l), zero)
    return conv


def DG(om, a, ks, conv, LL, I, new):
    """rows |k| <= N (row 0: phase) of G' for the columns (k', j), k' in ks"""
    M = new(dim, 6 * len(ks))
    keys = sorted({(r, j) for r, j, _ in conv})
    for ci, kp in enumerate(ks):
        for j in range(6):
            col = 6 * ci + j
            if j == 5 and abs(kp) <= N:                                 # phase: sum over |k|<=N of a_k[5] is 1
                M[0, col] = 1
            if abs(kp) <= N:
                for r in range(6):
                    M[idx(kp, r), col] += LL[r][j]
                M[idx(kp, j), col] += -I * om * kp
        for r, j in keys:
            for k in range(max(-N, kp - N), min(N, kp + N) + 1):
                M[idx(k, r), 6 * ci + j] += conv[r, j, k - kp]
    return M


convf = cols(af, 0j, Qf)
Jf = np.zeros((dim, dim), complex)
Jf[:, 1:] = DG(om, af, range(-N, N + 1), convf, Lf, 1j, lambda a, b: np.zeros((a, b), complex))
for k in range(-N, N + 1):
    Jf[[idx(k, i) for i in range(6)], 0] = -1j * k * af[k + N]
Af = np.linalg.inv(Jf)                                                # approximate inverse, exact doubles


# ---------- refine the guess with Arb (chord iteration, midpoints only) ----------
def G(om, a, full):
    """G at a trigonometric polynomial of degree N; rows |k|<=N or |k|<=2N"""
    R = 2 * N if full else N
    out = {}
    P = [acb_poly([a[k][i] for k in range(2 * N + 1)]) for i in range(6)]
    prod = {(p, s_): P[p] * P[s_] for r, p, s_, q in QA}
    for k in range(-R, R + 1):
        g = [acb(0)] * 6
        if k == 0:
            g = [acb(x) for x in cA]
        if abs(k) <= N:
            v = a[k + N]
            for r in range(6):
                g[r] += sum((LA[r][j] * v[j] for j in range(6) if L[r][j]), acb(0)) - acb(0, 1) * om * k * v[r]
        for r, p, s_, q in QA:
            g[r] += q * prod[p, s_][k + 2 * N]
        out[k] = g
    g0 = sum((a[k + N][5] for k in range(-N, N + 1)), acb(0)) - 1
    return g0, out


a = [[acb(complex(af[k][i])) for i in range(6)] for k in range(2 * N + 1)]
omA = arb(om)
Aex = acb_mat([[acb(complex(x)) for x in row] for row in Af])
for it in range(14):
    g0, g = G(omA, a, False)
    v = acb_mat(dim, 1, [g0] + [g[k][i] for k in range(-N, N + 1) for i in range(6)])
    size = max(float(x.abs_upper()) for x in v.entries())
    d = Aex * v
    omA = (omA - d[0, 0].real).mid()
    for k in range(0, N + 1):                                         # keep a_{-k} = conj a_k exactly
        for i in range(6):
            x = (a[k + N][i] - d[idx(k, i), 0]).mid()
            if k == 0:
                x = acb(x.real)
            a[k + N][i] = x
            a[-k + N][i] = x.conjugate()
print(f"residual before last correction {size:.1e}; |a_k| at k = 0, 20, N/2, N:",
      [f"{max(float(abs(x).mid()) for x in a[k + N]):.1e}" for k in (0, 20, N // 2, N)])

if control:                      # must be rejected: frequency off by 0.1 %
    omA = (omA * arb("1.001")).mid()

# ---------- the proof of existence ----------
# weights: norm(omega, a) = w0 |omega| + sum_i w_i ||a_i||_1;  operator norm = max weighted column sum
# the weights are free; these balance the columns (rounded left Perron vector of the tail block)
w = [arb(1) / 32] + [arb(x) for x in (1, 12, 112, 0.3125, 5.5, 88)]
wr = [w[0]] + [w[1 + i] for _ in range(2 * N + 1) for i in range(6)]
g0, g = G(omA, a, True)
v = acb_mat(dim, 1, [g0] + [g[k][i] for k in range(-N, N + 1) for i in range(6)])
d = Aex * v
Y0 = sum((wr[i] * abs(d[i, 0]) for i in range(dim)), arb(0))
for k, x in g.items():
    if abs(k) > N:
        Y0 += sum((w[1 + i] * abs(x[i]) for i in range(6)), arb(0)) / (omA * abs(k))
Y0 = up(Y0)

t0 = time.time()
ctx.prec = 80
conv = cols(a, acb(0), QA)
ks = list(range(-2 * N, 2 * N + 1))
B = DG(omA, a, ks, conv, LA, acb(0, 1), lambda p, q: acb_mat(p, q))
B0 = acb_mat(dim, 1, [acb(0)] + [-acb(0, 1) * k * a[k + N][i] for k in range(-N, N + 1) for i in range(6)])
AB, AB0 = Aex * B, Aex * B0
norm1 = [sum((abs(a[k][i]) for k in range(2 * N + 1)), arb(0)) for i in range(6)]
# C[j]: bound for the weighted column sum of the non-derivative part (all rows)
C = []
for j in range(6):
    t = arb(0)
    for r in range(6):
        e = abs(LA[r][j])
        for rr, p, s_, q in QA:
            if rr == r and p == j:
                e += abs(q) * norm1[s_]
            if rr == r and s_ == j:
                e += abs(q) * norm1[p]
        t += w[1 + r] * e
    C.append(up(t))
Z1, zz = arb(0), (0, 0)
t = sum((wr[i] * abs(AB0[i, 0] - (1 if i == 0 else 0)) for i in range(dim)), arb(0)) / w[0]
Z1 = Z1.max(up(t))                                                    # omega column has no tail
for ci, kp in enumerate(ks):
    for j in range(6):
        col, dg = 6 * ci + j, (idx(kp, j) if abs(kp) <= N else -1)
        t = sum((wr[i] * abs(AB[i, col] - (1 if i == dg else 0)) for i in range(dim)), arb(0))
        zz = max(zz, (fl(t / w[1 + j]), kp))
        t += C[j] / (omA * (N + 1))                                   # rows |k| > N
        Z1 = Z1.max(up(t / w[1 + j]))
for j in range(6):                                                    # columns |k'| > 2N
    Z1 = Z1.max(up(C[j] / (omA * (N + 1)) / w[1 + j]))
nA, nAK = arb(0), arb(0)
for i in range(dim):
    t = sum((wr[r] * abs(Aex[r, i]) for r in range(dim)), arb(0)) / wr[i]
    nA = nA.max(up(t))
    if i:
        nAK = nAK.max(up(t * abs((i - 1) // 6 - N)))
nA, nAK = nA.max(up(1 / (omA * (N + 1)))), nAK.max(up(1 / omA))
qh = {}
for r, p, s_, q in QA:
    qh[p, s_] = qh.get((p, s_), arb(0)) + w[1 + r] * abs(q) / (w[1 + p] * w[1 + s_])
qm = arb(0)
for x in qh.values():
    qm = qm.max(up(x))
Z2 = up(2 * (nA * qm + nAK / w[0]))
print("largest finite part", zz, "tail part", [round(fl(C[j] / (omA * (N + 1)) / w[1 + j]), 4) for j in range(6)])
print(f"Y = {fl(Y0):.3e}, Z1 = {fl(Z1):.4f}, Z2 = {fl(Z2):.3e}   ({time.time() - t0:.0f} s)")
if control:
    sys.exit("control: Z1 >= 1, nothing proved, as it should be" if not Z1 < 1 else "CONTROL FAILED")
assert Z1 < 1
r = up(2 * Y0 / (1 - Z1))
assert Y0 + (Z1 + Z2 * r) * r < r and Z1 + Z2 * r < 1
print(f"PROVED: exactly one solution within r = {fl(r):.3e} of the trigonometric polynomial (norm: |omega|/32 + sum w_i ||a_i||_1)")

ctx.prec = 200
omB = arb(omA, up(r / w[0]))
Tb = 2 * arb.pi() / omB
r0, r = r, up(r / min(fl(x) for x in w[1:]))             # sup norm error of every component
y0 = [arb(sum((a[k][i] for k in range(2 * N + 1)), acb(0)).real, r) for i in range(6)]
print("T    =", Tb.str(25))
for i in range(6):
    print(f"y{i + 1}(0) =", y0[i].str(25))


def F(y):
    return [cA[i] + sum((LA[i][j] * y[j] for j in range(6)), arb(0))
            + sum((q * y[p] * y[s_] for rr, p, s_, q in QA if rr == i), arb(0)) for i in range(6)]


f0 = F(y0)
print("I3'/I3* at t = 0:", f0[5].str(10), "(> 0, so the orbit is not constant)")
assert f0[5] > 0

# ---------- the proof of stability ----------
n, D, m0 = 256, 40, 40
h = 2 * arb.pi() / n                                                  # variable theta = omega t


def lin(y, const):
    A = [[(LA[i][j] if const else arb(0)) for j in range(6)] for i in range(6)]
    for rr, p, s_, q in QA:
        A[rr][p] += q * y[s_]
        A[rr][s_] += q * y[p]
    return arb_mat(A)


inorm = lambda M: max((sum((abs(M[i, j]) for j in range(6)), arb(0)) for i in range(6)), key=lambda x: x.abs_upper())
rowq = [sum((abs(q) for rr, p, s_, q in QA if rr == i), arb(0)) for i in range(6)]
qrow = arb(0)
for x in rowq:
    qrow = qrow.max(up(2 * x))                                        # |lin(y+e)-lin(y)| <= qrow |e|_inf
fact = [arb(1)]
for i in range(1, m0 + 1):
    fact.append(fact[-1] * i)
# Taylor remainder of the polynomial p on a step, sup over components
rem = arb(0)
for i in range(6):
    rem = rem.max(up(sum((abs(a[k + N][i]) * (abs(k) * h) ** m0 for k in range(-N, N + 1)), arb(0)) / fact[m0]))
Ms, dmax, grid = [], arb(0), []
rng_lo, rng_hi = [arb(10**6)] * 6, [arb(-10**6)] * 6
for step in range(n):
    th = h * step
    ph = [acb(0, th * k).exp() for k in range(-N, N + 1)]
    base = [[a[k][i] * ph[k] for k in range(2 * N + 1)] for i in range(6)]
    p, ik = [], [acb(1)] * (2 * N + 1)
    for mm in range(m0):
        p.append([(dot(base[i], ik).real / fact[mm]) for i in range(6)])
        ik = [x * acb(0, k - N) for k, x in enumerate(ik)]
    Am = [lin(p[mm], mm == 0) for mm in range(m0)]
    grid.append(fl(p[0][5]))
    # range of the orbit on the step
    for i in range(6):
        s1 = sum((abs(p[mm][i]) * h ** mm for mm in range(1, m0)), arb(0)) + rem + r
        rng_hi[i] = rng_hi[i].max(up(p[0][i] + s1) if (p[0][i] + s1) > 0 else p[0][i] + s1)
        rng_lo[i] = rng_lo[i].min((p[0][i] - s1).lower())
    io = 1 / omA
    Ps = [arb_mat([[arb(int(i == j)) for j in range(6)] for i in range(6)])]
    for mm in range(D):
        S = arb_mat(6, 6)
        for l in range(mm + 1):
            if l < m0:
                S += Am[l] * Ps[mm - l]
        Ps.append((S * (io / (mm + 1))).mid())
    # defect: Psi' - lin(y)/omega Psi, coefficient by coefficient, with omega a ball
    iob = 1 / omB
    dfc = arb(0)
    for mm in range(D + m0):
        S = arb_mat(6, 6)
        for l in range(max(0, mm - D), min(mm, m0 - 1) + 1):
            S += Am[l] * Ps[mm - l]
        S = S * (-iob)
        if mm < D:
            S += Ps[mm + 1] * arb(mm + 1)
        dfc += up(inorm(S)) * h ** mm
    psi = sum((up(inorm(Ps[mm])) * h ** mm for mm in range(D + 1)), arb(0))
    dfc += qrow * (rem + r) * iob * psi
    nrmA = (sum((up(inorm(Am[mm])) * h ** mm for mm in range(m0)), arb(0)) + qrow * (rem + r)) * iob
    err = up(h * dfc * (h * nrmA).exp())
    M = arb_mat(6, 6)
    for mm in range(D, -1, -1):
        M = M * h + Ps[mm]
    Mm = M.mid()
    err = up(err + inorm(M - Mm))
    dmax = dmax.max(err)
    Ms.append(Mm)
print(f"variational equation: {n} steps, one-step error (inf norm) <= {fl(dmax):.2e}")
# K >= norm of every partial product of the midpoint matrices
ctx.prec = 700
K = arb(1)
for i in range(n):
    P = Ms[i]
    K = K.max(up(inorm(P)))
    for j in range(i + 1, n):
        P = Ms[j] * P
        K = K.max(up(inorm(P)))
    if i == 0:
        full = P
eps = up(K * ((1 + K * dmax) ** n - 1))
print(f"K = {fl(K):.3e}, error of the monodromy matrix <= {fl(eps):.2e}")
ctx.prec = 200
V = arb_mat([[arb(full[i, j], eps) for j in range(6)] for i in range(6)])
fv = arb_mat(6, 1, f0)
res = V * fv - fv
print("check V f = f:", max(float(x.abs_upper()) for x in res.entries()))
assert all(x.contains(0) for x in res.entries())
# deflation: V - f w^T with w = e_6 / f_6 has the multipliers of V with 1 replaced by 0
W = V - fv * arb_mat(1, 6, [arb(0)] * 5 + [1 / f0[5]])
Wf = np.array([[fl(W[i, j]) for j in range(6)] for i in range(6)])
TT, S = schur(Wf, output="complex")
print("multipliers (float):", np.sort_complex(np.diag(TT))[::-1])
S = S @ np.diag([1, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12])                 # shrinks the upper triangle
Sx = acb_mat([[acb(complex(x)) for x in row] for row in S])
R = Sx.inv() * acb_mat(W) * Sx
bound = arb(0)
for i in range(6):
    rad = sum((abs(R[i, j]) for j in range(6) if j != i), arb(0))
    print(f"   Gershgorin disc: |centre| = {fl(abs(R[i, i])):.10f}, radius <= {float(rad.abs_upper()):.2e}")
    bound = bound.max(up(abs(R[i, i]) + rad))
print(f"PROVED: all nontrivial multipliers have modulus <= {fl(bound):.8f}")
assert bound < 1
lam = float(max(np.diag(TT).real))
char = lambda x: (W - arb_mat([[arb(x) if i == j else arb(0) for j in range(6)] for i in range(6)])).det()
assert char(lam - 1e-10) * char(lam + 1e-10) < 0
print(f"PROVED: a real multiplier lies within 1e-10 of {lam:.10f}")
print("I3 on the orbit within [%.6f %%, %.6f %%]" % (float(rng_lo[5].lower()) * float(E[5]) * 100, float(rng_hi[5].upper()) * float(E[5]) * 100))
print("   values taken at grid points (error < 1e-20): %.5f %% and %.5f %%" % (min(grid) * float(E[5]) * 100, max(grid) * float(E[5]) * 100))
print("S_i, I_i > 0 on the orbit:", all(x > 0 for x in rng_lo), "; S_i + I_i < 1:", all(rng_hi[i] * q2(E[i]) + rng_hi[3 + i] * q2(E[3 + i]) < 1 for i in range(3)))

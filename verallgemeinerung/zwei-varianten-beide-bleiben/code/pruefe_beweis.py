"""Numerical checks of single steps of the proof (hints, the proof does not use them).

1. Theorem 3: monotone iteration from the two corners ends in equilibria with both variants (random networks).
2. Lemma 5 for example D: from states without one variant, how long until its linear growth doubles?
3. Theorem 5 for example D: the quadratic form S, exact check with fractions that it has the needed properties.
"""
import warnings
from multiprocessing import Pool
import numpy as np
from fractions import Fraction as Fr
from scipy.integrate import solve_ivp
from scipy.linalg import solve_continuous_lyapunov
from angriff import alone, draw, rhs, rho

warnings.simplefilter('ignore')
np.set_printoptions(precision=5, linewidth=150)
rng = np.random.default_rng(7)

# 1 ---------------------------------------------------------------------------------------------
def perron(A):
    w, V = np.linalg.eig(A); k = w.real.argmax(); v = np.abs(V[:, k].real); return w[k].real, v / v.max()

worst, two, count = 0, 0, 60
for _ in range(count if __name__ == '__main__' else 0):
    P, f, eps = draw(rng, 'attack')
    W, M, g1, g2, d1, d2 = P
    r1, r2 = 1 + g1 / d1, 1 + g2 / d2
    A = W * r1[:, None] / g1[:, None] / r1[None, :]; B = M * r2[:, None] / g2[:, None] / r2[None, :]
    U1, V2 = alone(A), alone(B)
    _, eta = perron((1 - U1)[:, None] * B); _, zeta = perron((1 - V2)[:, None] * A)
    e = 1e-7
    F = lambda U, V: ((1 - V) * (A @ U) / (1 + A @ U), (1 - U) * (B @ V) / (1 + B @ V))
    ends = []
    for U, V, sign in ((U1, e * eta, -1), (e * zeta, V2, 1)):
        a, b = F(U, V)
        assert (sign * (a - U) >= -1e-13).all() and (sign * (b - V) <= 1e-13).all(), 'corner condition'
        for _ in range(400000):
            a, b = F(U, V); done = max(abs(a - U).max(), abs(b - V).max()) < 1e-15; U, V = a, b
            if done: break
        u, v = U / r1, V / r2; x = 1 - U - V
        worst = max(worst, abs(x * (W @ u) - g1 * u).max(), abs(x * (M @ v) - g2 * v).max())
        assert U.min() > 0 and V.min() > 0 and x.min() > 0
        ends.append(np.r_[U, V])
    two += abs(ends[0] - ends[1]).max() > 1e-6
if __name__ == '__main__': print('1. networks', count, 'largest residual', worst, 'corners lead to different equilibria', two)

# 2 ---------------------------------------------------------------------------------------------
W = np.array([[3, 1, 1], [0, 2, 4], [3, 0, 1]], float); M = np.array([[2, 6, 0], [0, 5, 2], [1, 0, 0]], float)
T, o = 100., np.ones(3)
def doubling(job):                   # resident with matrix A, missing variant with matrix B; s = (a, r, z)
    A, B, y0, th = job
    def f(t, s):
        a, r, z = s.reshape(3, 3); x = 1 - a - r
        return np.r_[x * (A @ a) - a, a - r / T, x * (B @ z) - z]
    hit = lambda t, s: s[6:].sum() - 2; hit.terminal = True; hit.direction = 1
    r = solve_ivp(f, (0, 5000), np.r_[y0, th], method='DOP853', rtol=1e-7, atol=1e-200, first_step=1e-4, events=hit)
    return r.t_events[0][0] if len(r.t_events[0]) else np.inf, r.y[6:].sum(0).min()
if __name__ == '__main__':
    with Pool() as pool:
        for name, A, B in (('variant 2', W, M), ('variant 1', M, W)):
            jobs = []
            for k in range(120):
                a = 10 ** rng.uniform(-8, 0, 3) * rng.integers(0, 2, 3); r = rng.uniform(0, 1, 3) ** .3
                s = a + r; a, r = a / np.maximum(s, 1), r / np.maximum(s, 1)
                jobs.append((A, B, np.r_[a, r] + 1e-30, np.eye(3)[k % 3] + 1e-30))
            res = np.array(pool.map(doubling, jobs))
            print('2.', name, 'longest doubling time', res[:, 0].max(), 'deepest dip before', res[:, 1].min())

# 3 ---------------------------------------------------------------------------------------------
def jac(u, v, x):
    J = np.zeros((12, 12), dtype=object); J[:] = Fr(0); d = Fr(1, 100)
    for i in range(3):
        fu, fv = sum(int(W[i, j]) * u[j] for j in range(3)), sum(int(M[i, j]) * v[j] for j in range(3))
        for j in range(3): J[i, j] += x[i] * int(W[i, j]); J[3 + i, 3 + j] += x[i] * int(M[i, j])
        for b in range(4): J[i, 3 * b + i] -= fu; J[3 + i, 3 * b + i] -= fv
        J[i, i] -= 1; J[3 + i, 3 + i] -= 1
        J[6 + i, i] += 1; J[9 + i, 3 + i] += 1; J[6 + i, 6 + i] -= d; J[9 + i, 9 + i] -= d
    return J
def posdef(A):                       # exact elimination
    A = A.copy(); n = len(A)
    for k in range(n):
        if A[k, k] <= 0: return False
        for i in range(k + 1, n): A[i, k:] = A[i, k:] - A[i, k] / A[k, k] * A[k, k:]
    return True
q = Fr(1, 1212)
u, v, x = [4 * q, 6 * q, 6 * q], [6 * q, 4 * q, 2 * q], [Fr(1, 6), Fr(1, 6), Fr(1, 3)]
J = jac(u, v, x); kap = Fr(1, 500)
Jf = J.astype(float) - float(kap) * np.eye(12)
print('3. eigenvalues with largest real part', sorted(np.linalg.eigvals(J.astype(float)), key=lambda z: -z.real)[:3])
w, Z = np.linalg.eig(Jf)             # adapted scaling, then S from J'S + SJ = P
Z = np.column_stack([Z.real[:, k] if w[k].imag >= 0 else Z.imag[:, k] for k in range(12)]); Zi = np.linalg.inv(Z)
S = solve_continuous_lyapunov(Jf.T, Zi.T @ Zi); S = (S + S.T) / 2; S /= abs(S).max()
R = np.array([[Fr(round(S[i, j] * 10 ** 9), 10 ** 9) for j in range(12)] for i in range(12)], dtype=object)
Q = J.T @ R + R @ J - 2 * kap * R
e = np.linalg.eigh(S)[1][:, -1]; e = np.array([Fr(round(t * 1000), 1000) for t in e], dtype=object)
print('   exact: J\'S + SJ - 2kS positive definite', posdef(Q), ' e\'Se > 0', e @ R @ e > 0,
      ' signs of S (floating point)', (np.linalg.eigvalsh(S) > 0).sum(), 'positive')

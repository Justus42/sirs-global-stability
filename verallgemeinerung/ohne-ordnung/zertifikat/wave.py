"""The wave of the limit model in fixed point arithmetic with 160 bits: Newton's method with a derivative in
floating point, then Taylor series on eight pieces of the step. Writes work/wave.pkl. Nothing here is trusted:
Lean checks the numbers. Usage: wave.py"""
import pickle
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp

here = Path(__file__).resolve().parent
n, m, c = 200, .1995, .002847; J = 2*n; i = np.arange(n); pr = (i - 1) % n
N, Q = 8, 160; ONE = 1 << Q


def rhs(X):
    z, P = np.exp(X[:n]), np.exp(X[n:]/20)
    return np.r_[m*(1/z - 1/(P[pr]*z[pr])), 20*c*(1/P - z)]


def lin(X):
    z, P = np.exp(X[:n]), np.exp(X[n:]/20); M = np.zeros((J, J)); D = P[pr]*z[pr]
    M[i, i] = -m/z; M[i, pr] += m/D; M[i, n+pr] += m/D/20; M[n+i, n+i] = -c/P; M[n+i, i] = -20*c*z
    return M


def newton_matrix(X0, tau):
    """End of the step, and the matrix of Newton's method; the last row fixes log zeta of pair 199."""
    f = lambda s, Y: np.r_[tau*rhs(Y[:J]), (tau*lin(Y[:J]) @ Y[J:].reshape(J, J)).ravel()]
    Y = solve_ivp(f, (0, 1), np.r_[X0, np.eye(J).ravel()], method='DOP853', rtol=1e-12, atol=1e-14).y[:, -1]
    X, V = Y[:J], Y[J:].reshape(J, J); S = np.zeros((J, J)); S[i, pr] = 1; S[n+i, n+pr] = 1
    ell = np.zeros(J); ell[n-1] = 1
    return X - S @ X0, np.block([[V - S, rhs(X)[:, None]], [ell[None, :], np.zeros((1, 1))]])


fixed = lambda a: np.array([int(Fr(float(x))*ONE) for x in a], object)
pre = lambda a: np.roll(a, 1)
mul = lambda a, b: (a*b) >> Q


def series(z0, q0, tau, D=31):
    """Taylor coefficients of z, q, 1/z, 1/q, 1/(qz) on one piece."""
    al = [(ONE*ONE)//z0]; be = [(ONE*ONE)//q0]; z = [z0]; q = [q0]; ga = [mul(al[0], be[0])]
    M = (tau*399//2000)//N; C = (tau*2847//10**6)//N
    co = lambda a, b, d: sum(a[k]*b[d-k] for k in range(d+1)) >> Q
    for d in range(D):
        o = ONE if d == 0 else 0; gm = [pre(g) for g in ga]
        nz = M*(o - co(z, gm, d)) >> Q; nq = C*(o - co(q, z, d)) >> Q
        na = -M*co(al, [x-y for x, y in zip(al, gm)], d) >> Q
        nb = -C*co(be, [x-y for x, y in zip(be, z)], d) >> Q
        for L, t in ((z, nz), (q, nq), (al, na), (be, nb)): L.append(t//(d+1))
        ga.append(co(al, be, d+1))
    return z, q, al, be, ga


def run(z0, q0, tau):
    P = []
    for _ in range(N):
        s = series(z0, q0, tau); P.append(s); z0 = sum(s[0]); q0 = sum(s[1])
    return P, z0, q0


if __name__ == '__main__':
    w = np.load(here.parent / 'grenzuebergang' / 'wave_start.npy'); X0 = np.r_[w[:n], 20*w[n:]]; tau = 1.00004679
    gap, M = newton_matrix(X0, tau); d = np.linalg.solve(M, np.r_[gap, 0]); X0 = X0 - d[:J]; tau -= d[J]
    A = np.linalg.inv(newton_matrix(X0, tau)[1])
    z0 = fixed(np.exp(X0[:n])); q0 = fixed(np.exp(X0[n:]/20)); tau = int(Fr(float(tau))*ONE)
    for _ in range(6):
        P, z1, q1 = run(z0, q0, tau); gz = z1 - pre(z0); gq = q1 - pre(q0)
        g = np.r_[[float(Fr(int(a), int(b))) for a, b in zip(gz, pre(z0))],
                  [20*float(Fr(int(a), int(b))) for a, b in zip(gq, pre(q0))], 0.]
        print('gap %.1e' % abs(g).max(), flush=True)
        if abs(g).max() < 1e-38: break
        d = A @ g; z0 = z0 - mul(z0, fixed(d[:n])); q0 = q0 - mul(q0, fixed(d[n:J]/20)); tau -= int(Fr(float(d[-1]))*ONE)
    (here / 'work').mkdir(exist_ok=True)
    pickle.dump(dict(tau=tau, P=P), open(here / 'work' / 'wave.pkl', 'wb'))

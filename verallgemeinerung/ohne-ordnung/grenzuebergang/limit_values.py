"""Floating-point values of everything that BEWEIS.md, section 6, and the Lean structure `Certificate` ask of the
limit model (no proof). Coordinates: X = (log zeta_j, 20 log P_j). The start is wave_start.npy (log zeta, log P),
improved by Newton's method; the phase row is the unit vector at the pair with the largest speed."""
import numpy as np
from scipy.integrate import solve_ivp
n, m, c = 200, .1995, .002847; J = 2*n; i = np.arange(n); pr = (i - 1) % n
q = np.load('wave_start.npy'); X0 = np.r_[q[:n], 20*q[n:]]; tau = 1.00004679
def rhs(X):
    z, P = np.exp(X[:n]), np.exp(X[n:]/20); return np.r_[m*(1/z - 1/(P[pr]*z[pr])), 20*c*(1/P - z)]
def lin(X):
    z, P = np.exp(X[:n]), np.exp(X[n:]/20); M = np.zeros((J, J)); D = P[pr]*z[pr]
    M[i, i] = -m/z; M[i, pr] += m/D; M[i, n+pr] += m/D/20; M[n+i, n+i] = -c/P; M[n+i, i] = -20*c*z; return M
def step(X0, tau, grid):
    f = lambda s, Y: np.r_[tau*rhs(Y[:J]), (tau*lin(Y[:J]) @ Y[J:].reshape(J, J)).ravel()]
    S = solve_ivp(f, (0, 1), np.r_[X0, np.eye(J).ravel()], method='DOP853', rtol=1e-13, atol=1e-15, t_eval=grid)
    return S.y[:J].T, S.y[J:].T.reshape(-1, J, J)
R = np.zeros((J, J)); R[i, pr] = 1; R[n+i, n+pr] = 1
rows = lambda M: np.abs(M).sum(1).max()
ell = np.zeros(J); ell[np.argmax(np.abs(rhs(X0)[:n]))] = 1
for it in range(3):
    last = it == 2; X, V = step(X0, tau, np.linspace(0, 1, 65 if last else 2))
    M = np.block([[V[-1] - R, rhs(X[-1])[:, None]], [ell[None, :], np.zeros((1, 1))]])
    gap = X[-1] - R @ X0
    if not last:
        d = np.linalg.solve(M, np.r_[gap, 0]); X0 = X0 - d[:J]; tau -= d[J]
z, P = np.exp(X[:, :n]), np.exp(X[:, n:]/20); A = np.round(np.linalg.inv(M), 4)
rate = max((tau*(m*(1.05/(P[k][pr]*z[k][pr]) - 1/z[k]))).max() for k in range(len(X)))
print(f'tau {tau:.10f}   zeta {z.min():.4f} .. {z.max():.4f}   P {P.min():.4f} .. {P.max():.4f}')
print(f'gap |X(1) - R X(0)| {np.abs(gap).max():.1e}   speed {max(np.abs(rhs(x)).max() for x in X):.4f}   rate {rate:.4f}')
print(f'|V| {max(map(rows, V)):.4f}   |Dh| {max(rows(lin(x)) for x in X):.4f}')
print(f'phase row: unit vector at pair {int(np.argmax(ell))}   |A| {rows(A):.1f}   |1 - A M| {rows(np.eye(J+1) - A @ M):.1e} (A rounded to 4 digits)')
print(f'spread of log zeta at time 0: {np.ptp(X0[:n]):.2f}')

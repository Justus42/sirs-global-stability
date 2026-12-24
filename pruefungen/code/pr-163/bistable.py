"""Waves beside the stable equilibrium WITHOUT vaccination?  Example of Theorem 3 (R0=2, 10 stages, mean 50, p=0).
Implicit integrator (Radau, tight tolerances) in log i, independent of sims.cpp; then the periodic orbit by Newton on the
return map and its Floquet multipliers."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
import sys
R0, K, G = float(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); p = float(sys.argv[4]); q = K / G
A = np.zeros((K + 1, K + 1)); A[0, 1:] = -R0; A[1, 1:] = -p; A[1, 1] -= q
for j in range(2, K + 1): A[j, j - 1] = q; A[j, j] = -q
b = np.zeros(K + 1); b[0] = R0 - 1; b[1] = p
c = np.zeros(K + 1); c[0] = -R0; c[1] = 1 - p                       # terms in i = exp(u0)
def f(t, u): return A @ u * 1.0 + b + c * np.exp(u[0]) - A[:, 0] * u[0]
def J(t, u): M = A.copy(); M[:, 0] = c * np.exp(u[0]); return M
ist = (1 - 1 / R0 - p * G / R0) / (1 + G)
def run(u, T, rtol=1e-9, **k): return solve_ivp(f, (0, T), u, method="LSODA", jac=J, rtol=rtol, atol=1e-11, **k)
def pk(t, u): return A[0, 1:] @ u[1:] + b[0] + c[0] * np.exp(u[0])
pk.direction = -1
u = np.r_[np.log(1e-4), np.zeros(K)]
s = run(u, 120 * G, events=pk); P = s.y_events[0]
print("last peaks % after outbreak start:", [round(100 * np.exp(x[0]), 4) for x in P[-3:]], "period", np.diff(s.t_events[0])[-1])
if 100 * np.exp(P[-1][0]) > 1.05 * 100 * ist:
    # Newton on the return map to the section "peak": unknowns u (at the peak) and period, variational equation for multipliers
    x = P[-1].copy(); T = np.diff(s.t_events[0])[-1]; n = K + 1
    def flow(x, T):
        def g(t, w): u, M = w[:n], w[n:].reshape(n, n); return np.r_[f(t, u), (J(t, u) @ M).ravel()]
        r = solve_ivp(g, (0, T), np.r_[x, np.eye(n).ravel()], method="DOP853", rtol=1e-11, atol=1e-13); return r.y[:n, -1], r.y[n:, -1].reshape(n, n)
    for it in range(6):
        y, M = flow(x, T); F = np.r_[y - x, f(0, x)[0]]
        Z = np.zeros((n + 1, n + 1)); Z[:n, :n] = M - np.eye(n); Z[:n, n] = f(0, y); Z[n, :n] = J(0, x)[0]
        d = np.linalg.solve(Z, -F); x += d[:n]; T += d[n]
        if abs(F).max() < 1e-10: break
    m = np.linalg.eigvals(M); m = m[np.argsort(-abs(m))]
    print("periodic orbit: residual %.1e period %.5f peak %.5f %%" % (abs(F).max(), T, 100 * np.exp(x[0])), "| multipliers", np.round(m[:4], 6))
# how far from the equilibrium must one start?
for fac in (1.1, 2, .5, .3, .2, .1, .05, .01):
    u = np.r_[np.log(ist * fac), np.full(K, (ist + p / R0) / q)]; s = run(u, 100 * G, events=pk, rtol=1e-8)
    e = [100 * np.exp(x[0]) for x in s.y_events[0]]; print("  start i = %.2f i*, rest at equilibrium: last peak %.4f %% (i* = %.4f %%)" % (fac, e[-1] if e else np.nan, 100 * ist))

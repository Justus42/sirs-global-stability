"""Reviewer check, end to end (floating point, a hint only): late infectivity lambda ~ t^2 e^-t, large R0, rare very long protection,
two coupled towns. Linear chain: x1' = J - x1, x2' = x1 - x2, x3' = x2 - x3, F = R0 x3, protected M_i' = p_i x1 - g_i M_i.
Control: D in 20 equal steps (not in the class), where waves must remain."""
import numpy as np
from scipy.integrate import solve_ivp
def town(R0, rates, p, t1, chain=0, W=((1,),), y0=1e-3):
    W = np.array(W, float); n = len(W); g = np.array(rates, float); p = np.array(p, float); m = len(g) if not chain else chain
    def f(t, v):
        v = v.reshape(n, 3+m); x, M = v[:, :3], v[:, 3:]; S = 1 - x[:, 0] - M.sum(1); J = S*(R0*W @ x[:, 2]); d = np.empty_like(v)
        d[:, 0] = J - x[:, 0]; d[:, 1] = x[:, 0] - x[:, 1]; d[:, 2] = x[:, 1] - x[:, 2]
        d[:, 3:] = p*x[:, :1] - g*M if not chain else np.c_[x[:, :1], g[0]*M[:, :-1]] - g[0]*M
        return d.ravel()
    v0 = np.zeros((n, 3+m)); v0[0, 0] = y0; v0[0, 2] = y0; v0[1:, 2] = y0/10
    sol = solve_ivp(f, (0, t1), v0.ravel(), method='LSODA', rtol=1e-10, atol=1e-16, t_eval=np.linspace(0, t1, 40001))
    v = sol.y.reshape(n, 3+m, -1); S = 1 - v[:, 0] - v[:, 3:].sum(1); return S[:, -8000:]
def show(name, S, star): print(f"{name:66s} S range over the last fifth / S*: {S.min()/star:.6f} .. {S.max()/star:.6f}")
for R0 in (3, 50, 1000):
    show(f"R0 {R0}, 99.9% rate 2, 0.1% rate 0.001", town(R0, [2, .001], [.999, .001], 60000), 1/R0)
    show(f"R0 {R0}, 50% rate 0.5, 50% rate 0.002", town(R0, [.5, .002], [.5, .5], 60000), 1/R0)
show("two towns (R0 20, symmetric), 1% rate 0.001", town(20, [1, .001], [.99, .01], 60000, W=((.9, .1), (.1, .9))), 1/20)
show("control, D in 20 steps with mean 20, R0 3", town(3, [1.], [1.], 20000, chain=20), 1/3)

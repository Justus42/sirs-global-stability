"""How much do the numbers of (Z3) to (Z5) depend on where on the wave the clock starts? And an independent
check of V with a Runge-Kutta solver (DOP853). Needs /tmp/wave140.npz from wave_conditions.py."""
import numpy as np, sys
from multiprocessing import Pool
from scipy.integrate import solve_ivp
import wave_conditions as wc
n = 200; d = np.load('/tmp/wave140.npz'); X, tau = d['X'], float(d['tau']); w = wc.w; ww = np.r_[w, 1]
def rhs(s, S):
    S = S.reshape(400, -1); x = S[:, 0]
    return tau*np.hstack([wc.h(x).astype(float)[:, None], wc.Dh(x)@S[:, 1:]]).ravel()
def one(t0):
    x0 = X if t0 == 0 else solve_ivp(lambda s, x: tau*wc.h(x).astype(float), (0, t0), X, method='DOP853', rtol=1e-13, atol=1e-15).y[:, -1]
    if t0 == 0:
        S = solve_ivp(rhs, (0, 1), np.hstack([x0[:, None], np.eye(400)]).ravel(), method='DOP853', rtol=1e-9, atol=1e-12).y[:, -1].reshape(400, -1)
        return f't0=0: V(1) from DOP853 minus V(1) from Taylor: {np.abs(S[:, 1:] - d["V"]).max():.1e}'
    X1, V, st = wc.period(x0, np.longdouble(tau), 2)
    l = wc.h(x0).astype(float); M = np.block([[V - wc.Rm, wc.h(X1).astype(float)[:, None]], [l[None], np.zeros((1, 1))]])
    return f't0={t0:.2f}: e^a {st["ez"][0]:.4f}..{st["ez"][1]:.4f}  |V| {st["V"]:.4f}  lambda {st["lam"]:.4f}  |Dh| {st["Dh"]:.4f}  |h| {st["h"]:.4f}  |A| {wc.opn(np.linalg.inv(M), ww, ww):.1f}'
if __name__ == '__main__':
    with Pool(4) as p:
        for r in p.imap(one, [0, .1, .25, .4, .5, .6, .75, .9]): print(r, flush=True)

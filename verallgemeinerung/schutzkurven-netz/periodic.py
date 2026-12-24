"""Criterion with an error estimate, and a Newton solver for periodic courses of a network (orbit.py)."""
import numpy as np
def criterion(g, tau, p):
    """lower bound, floating point only (not interval arithmetic), of 1+Re g Phat(i x) for all x>0: grid + Lipschitz on [0,x1], |g sin/x|<=g/x beyond"""
    tau, p = np.array(tau, float), np.array(p, float); xm = 2*g; m = 4_000_000; dx = xm/m; T = p@tau; lo = np.inf; at = 0
    # f(x) = g*<sin x tau>/x ;  |f'| <= g*<tau^2>/2
    lip = g*(p@tau**2)/2
    for c in np.array_split(np.arange(1, m+1), 200):
        x = c*dx; f = g*(np.sin(np.outer(x, tau))@p)/x; j = f.argmin()
        if f[j] < lo: lo, at = f[j], x[j]
    return 1+lo-lip*dx/2, 1+lo, at
def periodic(net, a, L, it=30, tol=1e-12, scale=1.):
    n, N = net.n, net.N; t = 2*np.pi*np.arange(N)/N; a = a.ravel().copy(); s1 = np.zeros(n*N); s1[:N] = 2*np.sin(t)/N
    for k in range(it):
        R, J, S = net.residual(a, L, scale); rr = np.concatenate([R, [s1@a]]); e = abs(rr).max()
        if e < tol: return a.reshape(n, N), L, S, e
        d = np.linalg.solve(np.vstack([J, np.append(s1, 0)]), -rr); f = min(1, .3/abs(d[:-1]).max()); a += f*d[:-1]; L += f*d[-1]
    return None
def resample(a, N):
    f = np.fft.fft(a, axis=1); M = a.shape[1]; m = min(M, N)//2-1; g = np.zeros((len(a), N), complex); g[:, :m] = f[:, :m]; g[:, -m+1:] = f[:, -m+1:]; return np.fft.ifft(g, axis=1).real*N/M

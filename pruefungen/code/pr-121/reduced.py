"""Directed minimisation of the reduced loss E[eps, theta] of DOPPELT.md, section 3 (floating point, evidence only).
minimised by random descent in all six variables from many starts. Reported: smallest value of E / (sum of the four non-negative terms)."""
import numpy as np
rng = np.random.default_rng(1)
def h1(x):                                      # h(1+x), accurate for small x
    with np.errstate(all='ignore'):
        return np.where(np.abs(x) < 1e-3, x*x*(.5 - x*(1/3 - x*(.25 - x*(.2 - x/6)))), x - np.log1p(x))
hl = lambda t: h1(np.expm1(t))                   # h(e^t)

def E(k, y0, g, w, t, lam, d, rest, eps, th):
    """formula (7), g >= 0; t = ln p, u = M sqrt(p) e^lam. (4) = (7) is checked exactly in exact.py;
    (7) is used here because it does not cancel for large g. Differences p - 1, q - 1 enter through expm1.
    For p > 1 the slack d = N - g_x p and rest = k omega + (k-1) y0 are passed separately, so that m and Q are free of cancellation."""
    gx = g + 1 - y0; Y = 1 + g; ka = (k - 1)*gx; b = y0 + k*gx; al = k*gx/b; ct = k/((k - 1)*b); M = 1 + w; N = Y + w
    p1, q1, v1 = np.expm1(t), np.expm1(t/2), np.expm1(-t/2); q = np.exp(t/2); xi = g/N; K = M/N; m = np.where(t > 0, d + (1 - y0)*np.exp(t), M - g*p1); Qq = np.where((t > 0) & (w < 0), rest - (k - 1)*d, w + ka*p1)
    pos = 2*hl(-t/2) + M*xi*q1**2 + (gx - g)*hl(t) + ct*w*w + th*((Y + ka)*hl(-t) + k*gx*hl(t)); L = K*m/q*4*np.sinh(lam/2)**2
    B0 = xi*q1 - (1 + xi)*t/2
    return pos + 2*w*v1 + al*w*p1 + L + eps*K*Qq*(B0 + xi*q*hl(lam) - (1 - xi*q1)*lam), pos + L + 1e-300

def unpack(z, kmax):
    s = lambda t: 1/(1 + np.exp(-t))
    k = 1 + (kmax - 1)*s(z[0]); y0 = s(z[1]); g = np.exp(z[2]); gx = g + s(-z[1]); y0 = 1 - s(-z[1])
    f = np.tanh(z[3]); f1 = 2/(np.exp(2*np.abs(z[3])) + 1)                     # f1 = 1 - |f|
    w = np.where(f < 0, f*(1 - 1/k)*y0, f*(k - 1)*gx); rest = np.where(f < 0, (k - 1)*y0*f1, k*w + (k - 1)*y0)
    c = np.tanh(np.abs(z[4])); c1 = 2/(np.exp(2*np.abs(z[4])) + 1); slack = y0 + w                       # range (3): 0 <= g_x (p-1) <= slack
    return k, y0, g, w, np.where(z[4] > 0, np.log1p(slack*c/gx), z[4]), z[5], slack*c1, rest

def run(eps, th, kmax, n=8000, it=1200, free=False):
    z = np.stack([rng.normal(size=n)*3, rng.normal(size=n)*3, rng.normal(size=n)*3, rng.normal(size=n)*1.5, rng.normal(size=n)*1.5, rng.normal(size=n)*1.5])
    if free: z = np.vstack([z, rng.normal(size=n)*2])          # eps itself, theta at its lower bound 4eps/(1-eps)^2
    def f(z):
        a = unpack(z, kmax); e, t = (eps, th)
        if free: e = 1/(1 + np.exp(-z[6])); t = 4*e/(1 - e)**2
        with np.errstate(all='ignore'): v, s = E(*a, e, t); r = v/s
        size = np.abs(a[4]) + np.abs(a[3]) + np.abs(a[5])         # stay away from round-off at the equilibrium
        return np.where(np.isfinite(r) & (size > 1e-5) & (s > 1e-11), r, np.inf)
    best = f(z); step = np.full(n, .5)
    for _ in range(it):
        c = z + rng.normal(size=z.shape)*step*(rng.random(z.shape) < .5); v = f(c); ok = v < best
        z = np.where(ok, c, z); best = np.where(ok, v, best); step = np.clip(np.where(ok, step*1.4, step*.93), 1e-4, 2)
    i = np.argmin(best); a = unpack(z[:, i], kmax)
    return best[i], int((best < -1e-7).sum()), [float(f'{float(q):.4g}') for q in a[:6]]
def job(a):
    nm, e, t, km, free = a; return f'{nm:28s} k<={km:<3d}', run(e, t, km, free=free)
if __name__ == '__main__':
    from multiprocessing import Pool
    jobs = [('(0,0)', 0., 0., 2, 0), ('A (1/4,1)', .25, 1., 2, 0), ('B (1,10)', 1., 10., 2, 0), ('theta = 4e/(1-e)^2, e free', 0, 0, 2, 1),
            ('control (0,0)', 0., 0., 8, 0), ('control A', .25, 1., 12, 0), ('slack: eps 1, theta 0.3', 1., .3, 2, 0), ('control theta minimal, e free', 0, 0, 8, 1)]
    print('columns: smallest ratio, number of 8000 descents ending below -1e-7, best point [k, y0, g, omega, ln p, lambda]')
    with Pool(4) as P:
        for nm, r in P.imap(job, jobs): print(nm, *r, flush=True)

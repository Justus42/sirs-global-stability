"""Rotating waves on a ring of n identical city pairs (M, C). Floating point only: a hint, not a proof.

Everything is normalised by the endemic equilibrium: p = x/x*, v = y/y*, u = z/z*, phi = infection pressure / F*.
  p' = A(1-p) - F(p phi - 1) + B(u-1),   v' = r(p phi - v),   u' = e(v-u),
  A = muS, F = F*, B = delta z*/x*, r = gamma+muI, e = delta+muR.
Limit cities:  M: v' = m(1 - v/phi);   C: R' = c(1 - phi R), output phi R.
Ring: input of the next city = output v of the previous one; wave: pair j = pair 0 delayed by j/n periods.

usage: wave.py start | wave.py eps | wave.py mild
  mild: solve again, on finer grids, for the wave stored in results/mild_n400.npz (rates fixed, period free)
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp


class Grid:
    """periodic trigonometric collocation in a stretched time, dense near the steep front at t = 0"""
    def __init__(s, N, w=.5, rho=.02):
        s.N, s.w, s.rho = N, w, rho
        s.sg = np.arange(N)/N - .5
        lo, hi = np.full(N, -.5), np.full(N, .5)
        for _ in range(60):
            mid = (lo+hi)/2
            g = s.S(mid) < s.sg
            lo, hi = np.where(g, mid, lo), np.where(g, hi, mid)
        s.t = (lo+hi)/2
        q = np.exp(-2*np.pi*rho)
        s.ds = (1-w) + w*(1-q*q)/(1-2*q*np.cos(2*np.pi*s.t)+q*q)
        s.wt = 1/s.ds/N
        s.wt /= s.wt.sum()
        k = np.arange(N)
        d = k[:, None]-k[None]
        with np.errstate(all='ignore'):
            s.D = s.ds[:, None]*np.where(d == 0, 0, np.pi*(-1.)**d/np.sin(np.pi*d/N))

    def S(s, t):
        t = (t+.5) % 1-.5
        return (1-s.w)*t + s.w*np.arctan(np.tan(np.pi*t)/np.tanh(np.pi*s.rho))/np.pi

    def ev(s, t):
        """matrix evaluating the interpolant at times t"""
        x = s.S(np.atleast_1d(t))[:, None]-s.sg[None]
        sn = np.sin(np.pi*x)
        with np.errstate(all='ignore'):
            E = np.sin(np.pi*s.N*x)/(s.N*sn)
        return np.where(np.abs(sn) < 1e-13, 1., E)

    def H(s, l):
        return s.wt@(np.exp(l)-1-l)


def limit_pair(G, l, m, c):
    """l = ln(input of M) -> ln v (output of M), ln(output of C), Jacobian, d/dln m, d/dln c"""
    N = G.N
    q = np.exp(-l)
    Ai = np.linalg.inv(G.D+np.diag(m*q))
    v = Ai@np.full(N, m)
    J1 = Ai*(m*q*v)/v[:, None]
    pm = Ai@(1-q*v)*m/v
    Bi = np.linalg.inv(G.D+np.diag(c*v))
    R = Bi@np.full(N, c)
    J2 = np.eye(N)-Bi*(c*v*R)/R[:, None]
    return np.log(v), np.log(v*R), J2@J1, J2@pm, Bi@(1-v*R)*c/R


def city(G, l, q):
    """full city, q = (A,F,B,r,e): ln v, Jacobian, derivatives by ln q, and p, v, u"""
    A, F, B, r, e = q
    N, I, D, f = G.N, np.eye(G.N), G.D, np.exp(l)
    Vr, E = np.linalg.inv(D+r*I)*r, np.linalg.inv(D+e*I)*e
    X = np.linalg.inv(D+np.diag(A+F*f)-B*E@(Vr*f))
    p = X@np.full(N, A+F-B)
    v = Vr@(f*p)
    u = E@v
    dp = X@(-np.diag(F*f*p)+B*E@(Vr*(f*p)))
    J = Vr@(np.diag(f*p)+f[:, None]*dp)/v[:, None]
    z = np.zeros(N)
    P = []
    for a, b, c in ((A*(1-p), z, z), (-F*(p*f-1), z, z), (B*(u-1), z, z), (z, r*(p*f-v), z), (z, z, e*(v-u))):
        v0 = Vr@(b/r)
        P.append((v0+Vr@(f*(X@(a+B*(E@v0+c/e)))))/v)
    return np.log(np.maximum(v, 1e-300)), J, np.array(P).T, p, v, u


def newton(step, G, l, par, free, Hfix=None, it=20, tol=1e-10):
    """solve l = step(l, par), par = par0 + free * s; min-norm Newton with a phase condition"""
    N = G.N
    T = np.array(free, float).T
    ref = l.copy()
    dl = G.D@ref*G.wt
    dl /= np.linalg.norm(dl)
    best = 1e9
    for _ in range(it):
        o, J, P = step(l, par)
        r = np.r_[l-o, dl@(l-ref)]
        JJ = np.block([[np.eye(N)-J, -P@T], [dl[None], np.zeros((1, T.shape[1]))]])
        if Hfix is not None:
            r = np.r_[r, G.H(l)-Hfix]
            JJ = np.r_[JJ, np.r_[G.wt*(np.exp(l)-1), np.zeros(T.shape[1])][None]]
        nr = np.abs(r).max()
        if nr < tol or not np.isfinite(nr) or nr > 20*best:
            break
        best = min(best, nr)
        w = np.r_[np.sqrt(N*G.wt), np.full(T.shape[1], .3*np.sqrt(N))]
        s = w*np.linalg.lstsq(JJ*w, -r, rcond=1e-14)[0]
        s *= min(1, .4/np.abs(s).max())
        l, par = l+s[:N], par+T@s[N:]
    return l, par, nr


def limit_step(G, n):
    A = G.ev(G.t+1/n)

    def step(l, par):
        _, o, J, pm, pc = limit_pair(G, l, *np.exp(par))
        return A@o, A@J, A@np.c_[pm, pc]
    return step


def full_step(G, n):
    A = G.ev(G.t+1/n)

    def step(l, q):
        Q = np.exp(q)
        l1, J1, P1, *_ = city(G, l, Q[:5])
        l2, J2, P2, *_ = city(G, l1, Q[5:])
        return A@l2, A@J2@J1, A@np.c_[J2@P1, P2]
    return step


def front_guess(G, n, ratio=10.):
    """n -> infinity: (v-s)v'/v = -Theta, Theta' = v-1, with one front dropping from b to a (SATZ.md, end of section 5)"""
    A = ratio*np.log(ratio)/(ratio-1)
    a = (1-A*A/ratio)/((1+ratio)/2-A)
    s, b = a*A, a*ratio
    k, h = np.sqrt(s*(1-s)), 1e-4
    rhs = lambda t, y: [-y[1]*y[0]/(y[0]-s), y[0]-1]
    o = dict(rtol=1e-9, atol=1e-11, max_step=.02)
    up = solve_ivp(rhs, [0, 20], [s+h, -h*(1-s)/k], events=[lambda t, y: (y[0]-b) if y[1] > 0 else 1.], **o)
    dn = solve_ivp(rhs, [0, -20], [s-h, h*(1-s)/k], events=[lambda t, y: y[0]-a], **o)
    i = np.where((up.y[1] > 0) & (up.y[0] < b))[0][0]
    j = np.where(dn.y[0] < a)[0]
    j = j[0] if len(j) else len(dn.t)
    t, v = np.r_[dn.t[:j][::-1], up.t[:i]], np.r_[dn.y[0][:j][::-1], up.y[0][:i]]
    T = np.ptp(t)
    t = (t-t[0])/T
    m = n*s
    x, lv = G.t, np.interp(G.t % 1, t, np.log(v))
    g = 1/(1+np.exp(-np.clip(x*m/.15, -500, 500)))
    lv = np.where(np.abs(x) < .25, np.where(x < 0, lv, np.log(b))*(1-g)+np.where(x >= 0, lv, np.log(a))*g, lv)
    return lv, np.log([m, T*T/m])


def limit_wave(n, N=401):
    """wave of the limit ring: first n = 400 from the front picture, then down to n"""
    G = Grid(N, .5, .01)
    l, par = front_guess(G, 400)
    l, par, nr = newton(limit_step(G, 400), G, l, par, np.eye(2), Hfix=G.H(l), it=40)
    assert nr < 1e-9
    k = 400.
    while k > n*1.0001:
        k1 = max(n, k*.95)
        l, par, nr = newton(limit_step(G, k1), G, l, par+np.log([k1/k, k/k1]), np.eye(2))
        assert nr < 1e-9, (k1, nr)
        k = k1
        rho = min(.05, .8/np.exp(par[0]))
        if rho > 1.3*G.rho:
            G1 = Grid(N, .5, rho)
            l, G = G.ev(G1.t)@l, G1
    return G, l, np.exp(par)


M0, C0 = 39.9, .5694                               # exact rates m0 = 399/10, c0 = 5694/10000 used in limit_proof.py


def eps_rates(e):
    """rates of SATZ.md, section 3"""
    F1 = 1/(2*M0*e*e)
    return np.log([1/e, F1, F1-1, 1/e, 1/e, e*e, C0+e, e, 1/e, 1.])


if __name__ == '__main__':
    what = sys.argv[1]
    if what == 'mild':
        d = np.load('results/mild_n400.npz')
        G0 = Grid(len(d['l']), float(d['w']), float(d['rho']))
        for N in (251, 351, 501):
            G = Grid(N, float(d['w']), float(d['rho']))
            g = G0.ev(G.t)@d['l']
            l2, q2, nr = newton(full_step(G, 400), G, g, d['q'], [np.ones(10)])
            print('N %d  residual %.1e  period %.12f  max|ln phi - stored| %.1e  ln phi in [%.4f, %.4f]' % (
                N, nr, np.exp(q2-d['q'])[0], np.abs(l2-g).max(), l2.min(), l2.max()), flush=True)
        sys.exit()
    G, l, (m, c) = limit_wave(200)
    if what == 'start':
        U, Ks = 8192, 700
        E = G.ev((np.arange(U)/U+.5) % 1-.5)
        lv, lo, *_ = limit_pair(G, l, m, c)
        a, v, P = np.exp(-E@lv), np.exp(E@lv), np.exp(E@(lv-lo))
        f = [np.fft.fft(x)/U for x in (a, v, P)]
        X = [np.r_[g[-Ks:], g[:Ks+1]] for g in f]
        np.savez('results/start_n200.npz', a=X[0], v=X[1], P=X[2], m=m, c=c)
        print('n 200, m %.6f, c %.6f, ln v between %.4f and %.4f' % (m, c, lv.min(), lv.max()))
    if what == 'eps':
        g = l
        for e in (1e-7, 1e-6, 3e-6, 1e-5, 3e-5):
            q = eps_rates(e)
            l2, q2, nr = newton(full_step(G, 200), G, g, q, [np.ones(10)])
            print('eps %g  residual %.1e  period %.8f  max|ln phi - limit| %.2e  ln phi in [%.3f, %.3f]  %s' % (
                e, nr, np.exp(q2-q)[0], np.abs(l2-l).max(), l2.min(), l2.max(), 'ok' if nr < 1e-9 else 'NOT SOLVED'))

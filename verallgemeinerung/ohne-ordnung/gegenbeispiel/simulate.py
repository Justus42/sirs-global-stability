"""Direct time integration of the original SIRS equations for all 2n cities (Radau IIA, order 3, fixed step).
The integrator knows nothing about waves; only the start values come from wave.py.

usage: simulate.py n400|eps1e-6 t_end dt noise power
t_end = 0: only print the rates and write the start values to results/start_*.csv (row j = pair j)
start = equilibrium * (wave/equilibrium)^power * exp(noise * normal)
"""
import json
import sys
import time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sl
import wave as wv


def sirs(q, gr):
    """normalised rates -> SIRS rates and equilibrium; gr = gamma/r is free"""
    A, F, B, r, e = q
    ga, de = r*gr, e*(B/F)/gr
    xs = 1/(1+(F-B)/A)
    return dict(muS=A, muI=r-ga, muR=e-de, gamma=ga, delta=de, xs=xs, ys=F*xs/r, zs=ga*F*xs/r/e, F=F)


def load(name):
    if name == 'n400':
        d = np.load('results/mild_n400.npz')
        G = wv.Grid(len(d['l']), float(d['w']), float(d['rho']))
        return G, d['l'], np.exp(d['q']), 400
    G, l, _ = wv.limit_wave(200)
    e = float(name[3:])
    l, q, nr = wv.newton(wv.full_step(G, 200), G, l, wv.eps_rates(e), [np.ones(10)])
    assert nr < 1e-9
    return G, l, np.exp(q), 200


if __name__ == '__main__':
    name, tend, dt, noise, power = sys.argv[1], *map(float, sys.argv[2:6])
    G, l, Q, n = load(name)
    l1, _, _, p1, v1, u1 = wv.city(G, l, Q[:5])
    l2, _, _, p2, v2, u2 = wv.city(G, l1, Q[5:])
    a, b = sirs(Q[:5], np.sqrt(Q[2]/Q[1])), sirs(Q[5:], .5)
    w1, w2 = a['F']/b['ys'], b['F']/a['ys']
    R0 = np.sqrt(w1*w2/((a['gamma']+a['muI'])*(b['gamma']+b['muI'])))
    print(json.dumps(dict(n=n, period=1, M={k: repr(float(x)) for k, x in a.items()}, C={k: repr(float(x)) for k, x in b.items()},
                          W_M_from_C=repr(float(w1)), W_C_from_M=repr(float(w2)), R0=float(R0)), indent=1))
    eq = np.array([a['xs'], a['ys'], a['zs'], b['xs'], b['ys'], b['zs']])
    j = np.arange(n)
    E = G.ev((-j/n+.5) % 1-.5)
    X = eq*np.stack([E@f for f in (p1, v1, u1, p2, v2, u2)], 1)**power
    if tend == 0:
        np.savetxt('results/start_%s.csv' % name, X, fmt='%.17g', delimiter=',', comments='', header='x_M,y_M,z_M,x_C,y_C,z_C')
        sys.exit()
    if noise:
        X = X*np.exp(noise*np.random.default_rng(1).normal(size=X.shape))

    def rhs(X):
        x, y, z, X2, Y, Z = X.reshape(n, 6).T
        i1, i2 = w1*x*np.roll(Y, 1), w2*X2*y
        return np.stack([a['muS']*(1-x)-i1+a['delta']*z, i1-(a['gamma']+a['muI'])*y, a['gamma']*y-(a['delta']+a['muR'])*z,
                         b['muS']*(1-X2)-i2+b['delta']*Z, i2-(b['gamma']+b['muI'])*Y, b['gamma']*Y-(b['delta']+b['muR'])*Z], 1).ravel()

    I = np.arange(n)*6
    ip = np.roll(I, 1)

    def jac(X):
        x, y, z, X2, Y, Z = X.reshape(n, 6).T
        Yp, o = np.roll(Y, 1), np.ones(n)
        e = [(I, I, -a['muS']-w1*Yp), (I, ip+4, -w1*x), (I, I+2, a['delta']*o), (I+1, I, w1*Yp), (I+1, ip+4, w1*x),
             (I+1, I+1, -(a['gamma']+a['muI'])*o), (I+2, I+1, a['gamma']*o), (I+2, I+2, -(a['delta']+a['muR'])*o),
             (I+3, I+3, -b['muS']-w2*y), (I+3, I+1, -w2*X2), (I+3, I+5, b['delta']*o), (I+4, I+3, w2*y), (I+4, I+1, w2*X2),
             (I+4, I+4, -(b['gamma']+b['muI'])*o), (I+5, I+4, b['gamma']*o), (I+5, I+5, -(b['delta']+b['muR'])*o)]
        r, c, v = (np.concatenate(k) for k in zip(*e))
        return sp.csc_matrix((v, (r, c)), shape=(6*n, 6*n))

    A = np.array([[5/12, -1/12], [3/4, 1/4]])
    X, Id, D, T0 = X.ravel(), sp.identity(6*n, format='csc'), np.zeros(6*n), time.time()
    m, steps, lowest = 6*n, int(round(tend/dt)), np.inf
    print('# t, min and max of ln(y/y*) in the C cities, H = mean(y/y* - 1 - ln y/y*), smallest x,y,z relative to equilibrium so far')
    for k in range(steps+1):
        lowest = min(lowest, (X.reshape(n, 6)/eq).min())
        if k % max(1, steps//24) == 0:
            Y = X.reshape(n, 6)[:, 4]/b['ys']
            print('%.4f  %.4f %.4f  H %.6f  %.4f  (%.0fs)' % (k*dt, np.log(Y).min(), np.log(Y).max(), (Y-1-np.log(Y)).mean(), lowest, time.time()-T0), flush=True)
        if k == steps:
            break
        if k % 2 == 0:
            J = jac(X)
            lu = sl.splu(sp.bmat([[Id-dt*A[0, 0]*J, -dt*A[0, 1]*J], [-dt*A[1, 0]*J, Id-dt*A[1, 1]*J]], format='csc'))
        Z1, Z2 = D/3, D
        for _ in range(12):
            f1, f2 = rhs(X+Z1), rhs(X+Z2)
            s = lu.solve(np.r_[Z1-dt*(A[0, 0]*f1+A[0, 1]*f2), Z2-dt*(A[1, 0]*f1+A[1, 1]*f2)])
            Z1, Z2 = Z1-s[:m], Z2-s[m:]
            if (np.abs(s)/np.tile(np.abs(X), 2)).max() < 1e-11:
                break
        D, X = Z2, X+Z2
        assert np.isfinite(X).all() and X.min() > 0

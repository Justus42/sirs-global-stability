"""Turn a wave (npz from optimize.py) into rates of the original SIRS model, rounded to a few digits, and start values.
usage: export.py in.npz n name digits [N rho]   writes results/rates_<name>.txt and /tmp/<name>.start (see fullsim.cpp)"""
import os
import sys
import mpmath as mp
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block  # noqa: E402
import optimize as op  # noqa: E402
import wave as wv  # noqa: E402

mp.mp.dps = 40


def equilibrium(R):
    """rates [muS, gamma, muI, delta, muR, w] per city type (decimal strings) -> x*, y*, z* and (A, F, B, r, e), 40 digits"""
    R = [[mp.mpf(s) for s in r] for r in R]
    # y = c Y/(1 + d Y): composition of Moebius maps around the block, positive fixed point
    m = mp.eye(2)
    for S, g, i, d, u, w in R:
        r, e = g+i, d+u
        L = r-d*g/e                                  # S(1-x) = L y,  x w Y = r y
        m = mp.matrix([[S*w, 0], [L*w, r*S]])*m      # y = S w Y/(L w Y + r S)
    y = (m[0, 0]-m[1, 1])/m[1, 0]
    out = []
    for S, g, i, d, u, w in R:
        r, e = g+i, d+u
        L = r-d*g/e
        F = w*y
        y = S*F/(L*F+r*S)
        x, z = r*y/F, g*y/e
        out.append(((x, y, z), (S, F, d*z/x, r, e)))
    R02 = m[0, 0]/m[1, 1]
    return out, R02


def rounded(q, digits):
    """parameters of block.py -> decimal strings of the rates"""
    Q = np.exp(block.tochain(q))
    st = []
    for A, F, B, r, e in Q:
        t = np.sqrt(B/F)
        one = -np.expm1(.5*np.log1p((B-F)/F)) if B/F > .5 else 1-t      # 1 - sqrt(B/F)
        x = 1/(1+(F-B)/A)
        st.append([A, r*t, r*one, e*t, e*one, F, x, F*x/r])
    K = len(st)
    return [['%.*g' % (digits, v) for v in (s[0], s[1], s[2], s[3], s[4], s[5]/st[k-1][7])] for k, s in enumerate(st)], K


def params(eq):
    """equilibrium data -> parameters of block.py, without cancellation"""
    return np.array([[float(mp.log(A)), float(mp.log(F)), float(mp.log(F/B-1)), float(mp.log(r)), float(mp.log(e))] for _, (A, F, B, r, e) in eq])


def start_file(path, R, eq, G, l, st, n):
    """state of all cities at time 0; pair j = pair 0 delayed by j/n periods"""
    E = G.ev((-np.arange(n)/n+.5) % 1-.5)
    X, x = [], l
    for (xyz, _), (f, p, v, Qk) in zip(eq, st):
        u = np.linalg.solve(G.D+Qk[4]*np.eye(G.N), Qk[4]*v)
        X += [E@p*float(xyz[0]), E@v*float(xyz[1]), E@u*float(xyz[2])]
    X = np.array(X).T
    with open(path, 'w') as o:
        o.write('%d %d\n' % (len(R), n))
        for r, (xyz, _) in zip(R, eq):
            o.write(' '.join(r)+' %.17g\n' % float(xyz[1]))
        np.savetxt(o, X, fmt='%.17g')
    return X


if __name__ == '__main__':
    a = sys.argv
    d, n, name, dig = np.load(a[1]), int(a[2]), a[3], int(a[4])
    G = wv.Grid(len(d['l']), float(d['w']), float(d['rho']))
    l, q = d['l'], d['q'].reshape(-1, 5)
    if len(a) > 5:
        G, l = op.regrid(G, l, int(a[5]), float(a[6]))
    l, q, nr, _ = block.wave(G, l, q, n)
    R, K = rounded(q, dig)
    eq, R02 = equilibrium(R)
    q1 = params(eq)
    l, q2, nr, st = block.wave(G, l, q1, n)
    T = np.exp((q2-q1)[0, 0])                       # solved with all rates multiplied by T, so the true period is T
    print('residual %.1e  period %.12f  ln phi %.4f..%.4f  R0^%d = %s' % (nr, T, l.min(), l.max(), K, mp.nstr(R02, 12)))
    with open('results/rates_%s.txt' % name, 'w') as o:
        o.write('# n = %d blocks of %d cities; every city is infected only by the previous one\n# muS gamma muI delta muR W\n' % (n, K))
        for r in R:
            o.write(' '.join(r)+'\n')
        o.write('# x* y* z* | A F B r e\n')
        for xyz, Q in eq:
            o.write('# '+' '.join(mp.nstr(v, 15) for v in xyz)+' | '+' '.join(mp.nstr(v, 15) for v in Q)+'\n')
        o.write('# period %.12f\n' % T)
    start_file('/tmp/%s.start' % name, R, eq, G, l, st, n)
    np.savez('/tmp/%s.npz' % name, l=l, q=q2, q1=q1, w=G.w, rho=G.rho, n=n, T=T)

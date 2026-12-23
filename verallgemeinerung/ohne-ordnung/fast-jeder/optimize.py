"""Change the rates of a wave step by step so that the largest real part of its Floquet exponents falls.
usage: optimize.py in.npz out.npz n steps trust [N]      (npz: l, q (K,5) parameters as in block.py, w, rho)
Each step: exponents, finite-difference derivative by every rate, then a linear programme with bounded step."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import multiprocessing as mp  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
import numpy as np  # noqa: E402
from scipy.optimize import linprog  # noqa: E402
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block  # noqa: E402
import wave as wv  # noqa: E402


def regrid(G, l, N=None, rho=None):
    G1 = wv.Grid(N or G.N, G.w, rho or G.rho)
    return G1, G.ev(G1.t)@l


POOL = None
FREE = int(os.environ.get('FREE', '2'))            # parameter that follows when H is prescribed
SMIN = float(os.environ.get('SMIN', '-99'))        # lower bound for s = ln((F-B)/B): keeps the smallest death rates from vanishing


def deriv(args):
    G, l, q, n, ex, h, free, i = args
    q1, H = q.copy(), G.H(l)
    if i == free:
        H *= np.exp(h)
    else:
        q1.flat[i] += h
    l1, q1, nr, st = block.wave(G, l, q1, n, H=H, free=free)
    if nr > 1e-8:
        return None
    op, s = block.Op(G, st, n), []
    for z, psi in ex:
        if psi is None:
            r = block.real_roots(op, z.real-.02, z.real+.02, 5)
            z1 = r[0] if r else z.real
        else:
            z1 = block.refine(op, z, psi)[0].real
        s.append((z1-z.real)/h)
    return s, (l1-l)/h, (q1-q).ravel()/h


def step(G, l, q, n, ex, trust, h=1e-3, free=FREE):
    """one linear-programming step in all parameters but number free, and in ln H instead; returns new l, q, H, predicted value"""
    K = q.size
    res = POOL.map(deriv, [(G, l, q, n, ex, h, free, i) for i in range(K)], chunksize=1)
    if any(r is None for r in res):
        raise RuntimeError('wave lost in derivative')
    S = np.array([r[0] for r in res]).T
    dl, dq = np.array([r[1] for r in res]), np.array([r[2] for r in res])
    z = np.array([z.real for z, _ in ex])
    # variables: d = d+ - d-, t.  The small price on |d| avoids useless moves along flat directions
    b = [(0, trust)]*(2*K)+[(None, None)]
    for i in range(2, K, 5):
        if i != free:
            b[K+i] = (0, max(0., min(trust, q.flat[i]-SMIN)))
            if q.flat[i] < SMIN:
                b[i] = (min(trust/2, SMIN-q.flat[i]),)*2
    A = np.c_[S, -S, -np.ones(len(ex))]
    r = linprog(np.r_[np.full(2*K, 1e-4), 1.], A_ub=A, b_ub=-z, bounds=b)
    d = r.x[:K]-r.x[K:2*K]
    return l+d@dl, q+(d@dq).reshape(q.shape), G.H(l)*np.exp(d[free]), r.x[-1]


def run(G, l, q, n, steps, trust, save=None, target=-1., verbose=True, floor=-.7):
    l, q, nr, st = block.wave(G, l, q, n, H=G.H(l), free=FREE)
    assert nr < 1e-8, nr
    ex = block.exponents(block.Op(G, st, n), floor, pool=POOL)
    top = ex[0][0].real
    for k in range(steps):
        t = time.time()
        try:
            l1, q1, H, pred = step(G, l, q, n, ex, trust)
            l1, q1, nr, st = block.wave(G, l1, q1, n, H=H, free=FREE)
            ok = nr < 1e-8 and np.abs(l1-l).max() < 1.5 and np.ptp(l1) > .5
            if ok:
                ex1 = block.exponents(block.Op(G, st, n), floor, pool=POOL)
                ok = len(ex1) > 0 and ex1[0][0].real < top+.02
        except (RuntimeError, np.linalg.LinAlgError, ValueError) as e:
            print('  ', repr(e)[:80])
            ok = False
        if not ok:
            trust /= 3
            if trust < 1e-4:
                break
            continue
        l, q, ex, top = l1, q1, ex1, ex1[0][0].real
        trust = min(trust*1.3, .5)
        if verbose:
            print('%3d top %.4f pred %.4f trust %.3f ln phi %.2f..%.2f | ' % (k, top, pred, trust, l.min(), l.max())
                  + ' '.join('%.3f%+.2fi' % (z.real, z.imag) for z, _ in ex[:4]) + ' | ' + ' '.join('%.2f' % x for x in q.ravel())
                  + ' %.0fs' % (time.time()-t), flush=True)
        if save:
            np.savez(save, l=l, q=q, w=G.w, rho=G.rho, n=n)
        if top < target:
            break
    return l, q, ex


if __name__ == '__main__':
    a = sys.argv
    d = np.load(a[1])
    n = float(a[3])
    G = wv.Grid(len(d['l']), float(d['w']), float(d['rho']))
    l, q = d['l'], d['q'].reshape(-1, 5)
    if len(a) > 6:
        G, l = regrid(G, l, int(a[6]), float(a[7]) if len(a) > 7 else None)
    POOL = mp.Pool(int(os.environ.get('WORKERS', '4')))
    while True:
        l, q, ex = run(G, l, q, n, int(a[4]), float(a[5]), a[2], float(os.environ.get('TARGET', '-1')))
        # NTO, NFAC: change n by the factor NFAC per stage until NTO (or until the target is reached)
        nto, fac = float(os.environ.get('NTO', '0')), float(os.environ.get('NFAC', '1.05'))
        if not nto or n == nto or (fac > 1 and ex[0][0].real < float(os.environ.get('TARGET', '-1'))):
            break
        for _ in range(6):
            n1 = min(nto, n*fac) if fac > 1 else max(nto, n*fac)
            l1, q1, nr, _ = block.wave(G, l, q, n1, H=G.H(l)*float(os.environ.get('HF', '1')), free=FREE)
            if nr < 1e-8 and np.abs(l1-l).max() < 1.5:
                break
            fac = fac**.5
        else:
            break
        n, l, q = n1, l1, q1
        print('n = %g, residual %.0e' % (n, nr), flush=True)

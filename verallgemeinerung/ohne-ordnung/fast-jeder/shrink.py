"""Make the ring as short (or the rates as mild) as possible while the wave stays stable.
The waves form a manifold in the space (wave l, all rates, ln n). Each step: tangent space of the manifold, derivatives of the Floquet
exponents along it by finite differences, a linear programme with bounded step, and projection back. This passes all folds.
usage: shrink.py in.npz out.npz steps trust margin [N rho]
env: SMIN lower bound for s = ln((F-B)/B), RMAX upper bound for ln of A, F, r, e (period = 1), WN weight of ln n, WR weight of the largest
log rate, WORKERS"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import multiprocessing as mp  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
import numpy as np  # noqa: E402
import scipy.linalg as sl  # noqa: E402
from scipy.optimize import linprog  # noqa: E402
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block  # noqa: E402
import wave as wv  # noqa: E402

env = os.environ.get
SMIN, RMAX, WN, WR = float(env('SMIN', '-99')), float(env('RMAX', '99')), float(env('WN', '1')), float(env('WR', '0'))


class Manifold:
    def __init__(s, G, K):
        s.G, s.K, s.N = G, K, G.N
        s.w = np.r_[1/np.sqrt(G.wt), np.ones(5*K+1)]            # scaled coordinate = value / w

    def res(s, u, ref, jac=True):
        G, N, m = s.G, s.N, 5*s.K
        l, q, n = u[:N], u[N:N+m].reshape(-1, 5), np.exp(u[-1])
        E = G.ev(G.t+1/n)
        o, J, _, st = block.chain(G, l, q)
        dl = (G.D@ref)*G.wt
        dl /= np.linalg.norm(dl)
        r = np.r_[l-E@o, dl@(l-ref)]
        if not jac:
            return r, st
        A = np.zeros((N+1, N+m+1))
        A[:N, :N], A[N, :N] = np.eye(N)-E@J, dl
        for i in range(m):
            q1 = q.copy()
            q1.flat[i] += 1e-5
            A[:N, N+i] = -E@(block.chain(G, l, q1)[0]-o)/1e-5
        A[:N, -1] = -(G.ev(G.t+np.exp(-1e-5)/n)-E)@o/1e-5
        return r, st, A

    def project(s, u, ref, it=12, tol=1e-10, A=None):
        """back to the manifold by minimum-norm Newton steps (with fixed A: chord iteration)"""
        best = 1e9
        for k in range(it):
            if A is None:
                r, st, B = s.res(u, ref)
            else:
                (r, st), B = s.res(u, ref, False), A
            nr = np.abs(r).max()
            if nr < tol:
                return u, st, nr
            if not np.isfinite(nr) or nr > 10*best:
                break
            best = min(best, nr)
            BB = B*s.w
            u = u-s.w*(BB.T@np.linalg.solve(BB@BB.T, r))
        return u, st, nr

    def tangent(s, u):
        r, st, A = s.res(u, u[:s.N])
        return sl.null_space(A*s.w, rcond=1e-13)*s.w[:, None], A


def slope(a):
    M, u, A, v, ex, h = a
    u1, st, nr = M.project(u+h*v, u[:M.N], A=None if nr_exact else A, it=10, tol=1e-9)
    if nr > 1e-8:
        return None
    o, out = block.Op(M.G, st, np.exp(u1[-1])), []
    for z, psi in ex:
        if psi is None:
            r = block.real_roots(o, z.real-.03, z.real+.03, 7)
            out.append(((min(r, key=lambda x: abs(x-z.real)) if r else z.real)-z.real)/h)
        else:
            out.append((block.refine(o, z, psi)[0].real-z.real)/h)
    return out


nr_exact = False


def main(G, u, K, steps, trust, margin, save, floor=-1.):
    M = Manifold(G, K)
    N = G.N
    pool = mp.Pool(int(env('WORKERS', '4')))
    u, st, nr = M.project(u, u[:N])
    assert nr < 1e-8, nr
    ex = block.exponents(block.Op(G, st, np.exp(u[-1])), floor, pool=pool)
    top = ex[0][0].real if ex else floor
    pick = np.linspace(0, N-1, 60).astype(int)
    for k in range(steps):
        t = time.time()
        V, A = M.tangent(u)
        d = V.shape[1]
        S = pool.map(slope, [(M, u, A, V[:, i], ex, 1e-3) for i in range(d)], chunksize=1)
        if any(s is None for s in S):
            print('   projection failed in derivative', [i for i, s in enumerate(S) if s is None], flush=True)
            S = [s or [0.]*len(ex) for s in S]
        S = np.array(S).T.reshape(len(ex), d)
        z = np.array([x.real for x, _ in ex])
        Q = u[N:N+5*K]
        rate = [i for i in range(5*K) if i % 5 != 2]
        while True:
            VQ = V[N:]
            # variables: a (d, free), slack, rmax
            rows, rhs = [], []

            def add(R, b, sl=0., rm=0.):
                rows.append(np.c_[R, np.full(len(R), sl), np.full(len(R), rm)])
                rhs.append(np.broadcast_to(b, len(R)).astype(float))
            add(S, -margin-z, -1.)
            for sg in (1, -1):
                add(sg*VQ, trust)
                add(sg*V[pick], 2*trust)
            add(-VQ[2:5*K:5], np.maximum(Q[2::5]-SMIN, -trust/2))
            add(VQ[rate], np.maximum(RMAX-Q[rate], -trust/2))
            add(VQ[rate], -Q[rate], 0., -1.)
            c = np.r_[WN*VQ[-1], 50., WR+1e-6]
            r = linprog(c, A_ub=np.concatenate(rows), b_ub=np.concatenate(rhs), bounds=[(None, None)]*d+[(0, None), (None, None)])
            if r.status:
                print('   linear programme:', r.message[:70])
                return u
            u1, st, nr = M.project(u+V@r.x[:d], u[:N])
            good = nr < 1e-8 and np.abs(u1[:N]-u[:N]).max() < 1.5
            if good:
                try:
                    ex1 = block.exponents(block.Op(G, st, np.exp(u1[-1])), floor, pool=pool)
                    top1 = ex1[0][0].real if ex1 else floor
                    good = top1 < max(top+.02, -margin+.03)
                except (np.linalg.LinAlgError, ValueError):
                    good = False
            if good:
                break
            trust /= 2.5
            if trust < 2e-4:
                print('   step too small')
                return u
        u, ex, top = u1, ex1, top1
        trust = min(1.5*trust, .4)
        l, q = u[:N], u[N:-1].reshape(K, 5)
        np.savez(save, l=l, q=q, w=G.w, rho=G.rho, n=np.exp(u[-1]))
        c = np.abs(np.fft.fft(l))
        print('%3d n %.1f top %.3f trust %.3f ln phi %.2f..%.2f res %.0e | ' % (k, np.exp(u[-1]), top, trust, l.min(), l.max(), c[N//2]/c.max())
              + ' '.join('%.2f%+.1fi' % (x.real, x.imag) for x, _ in ex[:3]) + ' | ' + ' '.join('%.2f' % x for x in q.ravel())
              + ' %.0fs' % (time.time()-t), flush=True)
    return u


if __name__ == '__main__':
    a = sys.argv
    d = np.load(a[1])
    G = wv.Grid(len(d['l']), float(d['w']), float(d['rho']))
    l, q, n = d['l'], d['q'].reshape(-1, 5), float(d['n'])
    if len(a) > 6:
        G1 = wv.Grid(int(a[6]), G.w, float(a[7]))
        G, l = G1, G.ev(G1.t)@l
    main(G, np.r_[l, q.ravel(), np.log(n)], len(q), int(a[3]), float(a[4]), float(a[5]), a[2])

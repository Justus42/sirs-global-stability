"""One sharp pulse per period 1, best P for a violation of (*), by sequential linear programming (Psi is concave in P, so every step descends).
S after the pulse is proportional to s+F(t), F = distribution function of (zeta mod 1).  ratio = Psi/(ln<S>-<ln S>); (*) says ratio >= 0.
mode 'peak': density of zeta rises up to cell m and falls afterwards.  slack > 0 relaxes Re Phat >= 0 (positive control).
usage: one_pulse.py N periods slack   (N cells per period, zeta <= periods)"""
import os; os.environ['OMP_NUM_THREADS'] = '1'
import sys
import numpy as np
from multiprocessing import Pool
from scipy.optimize import linprog
from common import lnm, fourier_rows


def job(a):
    N, per, s, m, slack = a; K = N*per; U = fourier_rows(K); b = np.full(len(U), slack)
    if m is not None:
        D = (np.eye(K, k=1)-np.eye(K))[:-1]; D[:m] *= -1; U = np.vstack([U, D]); b = np.r_[b, np.zeros(K-1)]
    B = np.array([(np.arange(K) % N) < j for j in range(N+1)], float); rng = np.random.default_rng(1); best = (9., 9.)
    for st in range(3):
        g = rng.normal(size=K) if st else ((np.arange(K) % N)-N/2+.5)**2; last = 9.
        for it in range(40):
            g = g-g.mean(); r = linprog(g/np.abs(g).max(), A_ub=U, b_ub=b, A_eq=np.ones((1, K)), b_eq=[1.], method='highs')
            if r.x is None: break
            S = s+B@r.x; v, va, vb = lnm(S[:-1], S[1:]); mS = ((S[:-1]+S[1:])/2).mean(); q = np.log(mS)-v.mean()
            val = v.mean()+np.log(np.log1p(1/s)); rt = val/q
            if rt > last-1e-9: break
            last = rt; best = min(best, (rt, val)); e = np.ones(N+1)/N; e[[0, -1]] /= 2
            d = np.zeros(N+1); d[:-1] += va/N; d[1:] += vb/N; g = (d/q-val/q**2*(e/mS-d))@B
    return best[0], a


if __name__ == '__main__':
    N, per, slack = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); peaks = [None]+[round(N*x) for x in (0, .1, .2, .3, .4, .5, .6, .8, 1.5)]
    with Pool(int(os.environ.get('PROCS', 4))) as P: R = P.map(job, [(N, per, s, m, slack) for s in (.03, .3, 3) for m in peaks], chunksize=1)
    print(f'N={N} zeta<={per} periods slack={slack}: smallest ratio, free P {min(r[0] for r in R if r[1][3] is None):.4f};  one peak',
          ' '.join(f'{m/N:.2f}:{min(r[0] for r in R if r[1][3] == m):.3f}' for m in peaks[1:]), flush=True)

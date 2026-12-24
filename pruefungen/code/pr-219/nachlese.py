"""Follow-up for head 3e7df4e: the two new examples (net_case2.json, net_case3.json) with the reviewer's own solver, and the new step in section 5.
usage: nachlese.py NET.json wave600.npz   or   nachlese.py F"""
import json, sys, numpy as np
from fractions import Fraction as Q
if sys.argv[1] == 'F':                                   # (M), (I2+), not (I1) => delta + eta <= l2, rho^ < l2, r^ < l3, P1 < P2 and (F)
    rng = np.random.default_rng(5); cnt = bad = 0; low = np.inf
    while cnt < 20000:
        al, ka, ga, de, nu = 10**rng.uniform(-2, 2, 5); da, dy = 10**rng.uniform(-3, 2, 2)*rng.integers(0, 2, 2); eta = 10**rng.uniform(-3, 2)*rng.integers(0, 2)
        rh, ro, eh = al+ka+da, ga+dy, de+eta
        if ka*(rh-ro) <= al*ga*(1+1e-6) or ka*(eh-ro) > al*ga: continue
        s = eh+nu; f2 = (s+np.sqrt(s*s-4*eta*nu))/2; f1 = eta*nu/f2
        l = np.sort(-np.roots([1, eh+rh+ro, eh*rh+eh*ro+rh*ro-de*ka, eh*rh*ro-de*(ka*ro+al*ga)]).real)
        if f1 > l[0]: continue
        P1, P2 = (rh-l[0])*(ro-l[0]), (l[1]-l[0])*(l[2]-l[0]); t = 1e-7*max(l[2], f2); cnt += 1
        bad += not (eh <= l[1]+t and ro <= l[1]+t and rh <= l[2]+t and P1 <= P2*(1+1e-7) and (f2-l[1])*P1-(eh-l[1])*P2 >= -t*P2); low = min(low, P2/P1)
    print('section 5: %d cities with (M), (I2+), not (I1); violations %d; smallest P2/P1 %.6f' % (cnt, bad, low)); sys.exit()
from ring import Ring
N = json.load(open(sys.argv[1])); M = N['M']; q = {k: Q(str(v)) for k, v in M.items()}; n = N['pairs']; w = np.load(sys.argv[2]); u = w['u'].reshape(6, n)
rh, ro, eh, ag = q['al']+q['ka']+q['da'], q['ga']+q['dy'], q['de']+q['eta'], q['al']*q['ga']
Nq = lambda p: (eh-p)*(rh-p)*(ro-p)-q['de']*(q['ka']*(ro-p)+ag); D = lambda p: p*p-(eh+q['nu'])*p+q['eta']*q['nu']
print(sys.argv[1].split('/')[-1], 'exact: (I1)', q['ka']*(rh-ro) <= ag, ' (I2+)', q['ka']*(eh-ro) <= ag, ' (I2)', q['ka']*(q['de']-ro) <= ag, ' gamma', q['ga'], ' f1 > 56.6:', D(Q('56.6')) > 0, ' l1 < 0.0012:', Nq(Q('0.0012')) < 0)
R = Ring(M, N['C'], N['WMC'], N['WCM'], n); X, T, Mat, V, Rot, k = R.slownewton(np.log(np.r_[u[0], u[4]]), float(w['T']), say=False)
x, T, res = R.newton(R.start(X), T, np.linalg.inv(Mat), k, 1e-9, say=False); a = x.reshape(6, n)[1]
print('   T %.8f  residual %.1e  infected / equilibrium in M %.4f .. %.4f' % (T, res, a.min(), a.max()))

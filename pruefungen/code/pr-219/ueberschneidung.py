"""Do the cities of the counterexample also fall under the other two open cases? (SATZ.md, 7b, with slightly changed rates in the cities M.)
Case "both inequalities fail": kappa slightly larger than 10000. Case "nobody recovers from stage two": gamma = 0 and a small alpha.
For gamma = 0 the variable y acts on nothing, so x, a, z solve the same equations as with alpha -> 0 and d_a = alpha; that system is solved
here (alpha 1e-12), and y is then the periodic solution of y' = alpha a - mu y. Floating point, no proof.
usage: ueberschneidung.py net.json wave600.npz KAPPA|gamma0   (wave600.npz is written by beispiel.py)"""
import json, sys, numpy as np
from fractions import Fraction as Q
from ring import Ring
N = json.load(open(sys.argv[1])); w = np.load(sys.argv[2]); n = N['pairs']; q = w['u'].reshape(6, n); X0 = np.log(np.r_[q[0], q[4]]); T0 = float(w['T'])
def first(M): k, a, g = Q(M['ka']), Q(M['al']), Q(M['ga']); return k*(a+k+Q(M['da'])) <= k*(g+Q(M['dy']))+a*g      # as in Rates.Covered
def second(M): k, a, g = Q(M['ka']), Q(M['al']), Q(M['ga']); return k*Q(M['de']) <= k*(g+Q(M['dy']))+a*g
def wave(name, M, true):
    print(name, {k: true[k] for k in ('ka', 'al', 'ga')}, '; first inequality:', first(true), ' second:', second(true), ' gamma > 0:', true['ga'] > 0, flush=True)
    R = Ring(M, N['C'], N['WMC'], N['WCM'], n); X, T, Mat, V, Rot, k = R.slownewton(X0.copy(), T0, say=False); A = np.linalg.inv(Mat)
    u, T, res = R.newton(R.start(X), T, A, k, 1e-9, say=False); a = u.reshape(6, n)[1]
    print('   T %.8f  residual %.1e  infected / equilibrium in M %.4f .. %.4f' % (T, res, a.min(), a.max()), flush=True)
B = N['M']
if sys.argv[3] == 'gamma0': al = 1e-5; wave('nobody recovers', dict(B, al=1e-12, da=al), dict(B, al=al, ga=0.))
else: M = dict(B, ka=float(sys.argv[3])); wave('kappa as given', M, M)

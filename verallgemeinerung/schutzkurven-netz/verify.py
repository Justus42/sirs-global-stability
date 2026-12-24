"""Final example: everything recomputed from example.json only.  (1) criterion with error bound, (2) both periodic orbits by Fourier-Newton, (3) direct simulation of the
original delay equations (simulate.cpp, different method), (4) controls: each city alone, and two equal cities."""
import json, os, subprocess, tempfile, numpy as np
from fractions import Fraction as Fr
from periodic import criterion, periodic, resample
from orbit import Net
ex = json.load(open('example.json')); g, K, P, ka = ex['gamma'], ex['tau'], ex['p'], ex['kappa']
print(json.dumps(ex)); F = lambda z: Fr(str(z))
T = [sum(F(p)*t for p, t in zip(P[i], K[i])) for i in (0, 1)]; X = [1/(1+F(ka[i])*(1+F(g[i])*T[i])) for i in (0, 1)]; Y = [F(ka[i])*X[i] for i in (0, 1)]
print('sum p', [str(sum(map(F, p))) for p in P], 'T', list(map(float, T)), 'x*', list(map(float, X)), 'y*', list(map(float, Y)))
W12, W21 = F(g[0])*F(ka[0])/Y[1], F(g[1])*F(ka[1])/Y[0]; print('W12', W12, float(W12), 'W21', W21, float(W21), 'R0', float(W12*W21/F(g[0])/F(g[1]))**.5)
for i in (0, 1): print('city', i+1, 'criterion: lower bound (floating point) %.6f, grid minimum %.6f at frequency %.4f' % criterion(g[i], K[i], P[i]))
laws = [(np.array(K[i], float), np.array(P[i])) for i in (0, 1)]; orb = {}
for e in (.02, .05, .1, .15, .2, .25, .3, .4, .5, .6, .7):
    N = 48; t = 2*np.pi*np.arange(N)/N; r = periodic(Net([[0, 1], [1, 0]], g, ka, laws, N), np.stack([e*np.cos(t)]*2), 6.97)
    if r is None or np.ptp(r[0]) < 1e-3: continue
    key = round(float(np.exp(r[0][0].max())), 4)
    if key in orb: continue
    a, L = r[0], r[1]
    for N in (96, 160): a, L, S, err = periodic(Net([[0, 1], [1, 0]], g, ka, laws, N), resample(a, N), L)
    # accurate extrema by trigonometric interpolation
    fine = np.exp(resample(a, 4000)); orb[key] = L; print('orbit: period %.10f residual %.1e  y1/y1* %.8f..%.8f  y2/y2* %.8f..%.8f min x/x* %.4f' % (L, err, fine[0].min(), fine[0].max(), fine[1].min(), fine[1].max(), S.min()))
# branch: prescribe the size, let one common factor sc on all immune periods adjust; sc = 1 is the example itself
net = Net([[0, 1], [1, 0]], g, ka, laws, 48); b = resample(a, 48); Lb = L; sc = 1.; e0 = 2*(b[0]@np.cos(2*np.pi*np.arange(48)/48))/48; prev = None
for e in np.arange(e0, e0*1.6, e0*.02):
    r = net.solve(b*(e/(2*(b[0]@np.cos(2*np.pi*np.arange(48)/48))/48)), Lb, e, sc, tol=1e-10)
    if r is None: print('branch lost at', e); break
    b, Lb, sc = r[0], r[1], r[2]
    if prev is not None and prev < 1 <= sc:
        q = periodic(net, b, Lb); a, L = q[0], q[1]
        for N in (96, 160): a, L, S, err = periodic(Net([[0, 1], [1, 0]], g, ka, laws, N), resample(a, N), L)
        fine = np.exp(resample(a, 4000)); print('orbit 2: period %.10f residual %.1e  y1/y1* %.8f..%.8f  y2/y2* %.8f..%.8f min x/x* %.4f' % (L, err, fine[0].min(), fine[0].max(), fine[1].min(), fine[1].max(), S.min())); break
    prev = sc
EXE = os.path.join(tempfile.mkdtemp(), 'simulate'); subprocess.run(['g++', '-O2', '-w', '-o', EXE, 'simulate.cpp'], check=True)
def sim(W, gs, tau, p, Yh, amp, Tm, dt, out, fr=2*np.pi/6.97):
    n = len(gs); s = f'{n}\n'+' '.join(repr(float(w)) for r in W for w in r)+'\n'+' '.join(map(repr, gs))+'\n'
    for i in range(n): s += f'{len(tau[i])} '+' '.join(f'{float(a)!r} {b!r}' for a, b in zip(tau[i], p[i]))+'\n'
    for i in range(n): s += f'{float(Yh[i])!r} {amp} 0\n'
    r = subprocess.run(EXE, input=s+f'{fr!r} {Tm} {dt} {out}\n', capture_output=True, text=True).stdout.strip().split('\n')
    if r[0].startswith('bad'): print(r[0]); return None
    return np.array([list(map(float, q.split())) for q in r])
if __name__ == '__main__':
    W = [[0, W12], [W21, 0]]
    for amp, Tm, dt in ((.1, 20000, .05), (.3, 20000, .05), (.6, 20000, .05), (.6, 100000, .05), (.6, 100000, .025), (.95, 100000, .05)):
        q = sim(W, g, K, P, Y, amp, Tm, dt, Tm/8); print(f'two cities, start amplitude {amp}, dt={dt}: y1/y1* range per window:', ' '.join('%.5f..%.5f' % (z[2]/float(Y[0]), z[3]/float(Y[0])) for z in q[1:]))
    # controls: each city keeps all its contacts (beta chosen so that its own equilibrium is the same x*)
    for i in (0, 1):
        q = sim([[F(g[i])/X[i]]], [g[i]], [K[i]], [P[i]], [Y[i]], .6, 20000, .05, 2500); print(f'city {i+1} alone, start .6:', ' '.join('%.5f..%.5f' % (z[2]/float(Y[i]), z[3]/float(Y[i])) for z in q[1:]))
        q = sim([[0, F(g[i])/X[i]], [F(g[i])/X[i], 0]], [g[i]]*2, [K[i]]*2, [P[i]]*2, [Y[i]]*2, .6, 20000, .05, 2500); print(f'two copies of city {i+1}, start .6:', ' '.join('%.5f..%.5f' % (z[2]/float(Y[i]), z[3]/float(Y[i])) for z in q[1:]))

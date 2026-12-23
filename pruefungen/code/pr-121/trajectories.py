"""Trajectories on mixed networks (floating point, evidence only), integrated in ln x, ln y, ln z so that tiny y is resolved.
Starts: y down to 1e-10 or infection in one city only (others 1e-14), and P far outside range (3).
Checks: convergence to the endemic equilibrium; every Z city enters range (3) in finite time and does not leave it.
Control: the same detector on networks whose immunity passes through 8 stages (known to oscillate for some rates)."""
import sys, time
import numpy as np
from scipy.integrate import solve_ivp
from model import *

def solve(f, jacrate, s0, target, pieces=6, horizon=40., rtol=1e-8):
    """integrate until the distance (in logs) to the target is < 1e-5, extending the time up to 'pieces' times"""
    t, s, out = 0., s0, []
    for i in range(pieces):
        T = horizon/jacrate*(1 if i == 0 else 2)
        for meth in ('LSODA', 'BDF'):
            q = solve_ivp(f, (t, t + T), s, method=meth, rtol=rtol, atol=rtol/100)
            if q.success and np.isfinite(q.y).all(): break
        else: return None, out
        out.append(q); t, s = q.t[-1], q.y[:, -1]
        if np.abs(s - target).max() < 1e-5: return True, out
    return False, out

def one(rng, kw, simple=False):
    net = network(rng, nmax=4, sd=.7, **kw); C = net[0]; n = len(C); eq = np.log(np.r_[par(C, 'X'), par(C, 'Y'), par(C, 'Z')])
    closed = np.array([c.kind == 'C' for c in C])
    def f(t, s):
        q = np.exp(np.clip(s, -700, 50)).reshape(3, n); return np.concatenate([d/v for d, v in zip(rhs(net, *q)[:3], q)])
    Jm = np.array([(f(0, eq + d) - f(0, eq - d))/2e-6 for d in np.eye(3*n)*1e-6]).T; ev = np.sort(-np.linalg.eigvals(Jm).real)
    # closed cities: x+y+z is conserved, one zero eigenvalue each (starts satisfy x+y+z = 1)
    ev = ev[np.argsort(np.abs(ev))][closed.sum():]; rate = ev.min()
    if rate <= 0: return 'unstable', C, None
    # time scale: also the growth rate of small infections (slow if R0 is near 1) and the one-sided slopes at the kinks
    G = (par(C, 'x0')[:, None]*net[1]) - np.diag(par(C, 'r')); grow = np.linalg.eigvals(G).real.max(); full = rate
    for side in (1, -1):
        Js = np.array([(f(0, eq + side*d) - f(0, eq))/(side*1e-7) for d in np.eye(3*n)*1e-7]).T; es = -np.linalg.eigvals(Js).real
        es = es[np.argsort(np.abs(es))][closed.sum():]; rate = min(rate, max(es.min(), 1e-3*full))
    rate = min(rate, max(grow, 1e-3*full))
    s0 = eq + rng.normal(size=3*n)*1.5; mode = rng.integers(3)
    if mode == 0: s0[n:2*n] = np.log(par(C, 'Y')) - rng.uniform(2, 23, n)
    if mode == 1: s0[n:2*n] = np.log(1e-14); s0[n + rng.integers(n)] = np.log(1e-3)
    if mode == 2: s0 += np.tile(rng.choice([-3, 3], n), 3)
    v = np.exp(s0).reshape(3, n); v = np.where(closed, v/v.sum(0), v); s0 = np.log(v).ravel()
    ok, out = solve(f, rate, s0, eq); left = 0
    if ok is False:                              # second look: tolerance 1e-11, restarted from the same start
        first = np.abs(out[-1].y[:, -1] - eq).max(); ok, o2 = solve(f, rate, s0, eq, pieces=8, rtol=1e-11)
        print(f'  second look: {[str(c.kind) for c in C]}, distance {first:.1e} -> {np.abs(o2[-1].y[:, -1] - eq).max():.1e}, linear rate {full:.1e}, rate used {rate:.1e}, growth of small infections {grow:.1e}', flush=True); out = o2 or out
    if ok:
        q = np.exp(np.concatenate([o.y for o in out], 1)).reshape(3, n, -1)
        for i, c in enumerate(C):
            if c.kind != 'Z': continue
            P = q[0, i] + q[1, i] + c.tau*q[2, i]; ins = (P >= c.mS/(c.k*c.q1)*(1 - 1e-6)) & (P <= c.mS/c.q1*(1 + 1e-6))
            left += (not ins[-1]) or (np.diff(ins.astype(int)) < 0).any()
    return ok, C, left

def staged(rng, m=8):
    """one closed city, immunity in m stages; equilibrium known, usually oscillating for large R0 and long immunity"""
    ga, de, W = 1., 10**rng.uniform(-1.5, 0), np.exp(rng.uniform(.5, 3)); X = ga/W; Y = (1 - X)/(1 + ga/de); Z = ga*Y/de/m; eq = np.log(np.r_[X, Y, np.full(m, Z)])
    def f(t, s):
        q = np.exp(np.clip(s, -700, 50)); x, y, z = q[0], q[1], q[2:]; J = W*x*y; return np.r_[m*de*z[-1] - J, J - ga*y, ga*y - m*de*z[0], m*de*(z[:-1] - z[1:])]/q
    s0 = eq + rng.normal(size=m + 2)*.3; v = np.exp(s0); s0 = np.log(v/v.sum()); return solve(f, .5*de, s0, eq, pieces=2)[0]

def run(seed, sec, what):
    rng = np.random.default_rng(seed); t0 = time.time(); r = dict(n=0, no=0, unstable=0, solver=0, left=0, mixed=0, notB=0); bad = []
    while time.time() - t0 < sec:
        if what == 'staged': ok = staged(rng); r['n'] += 1; r['no'] += ok is False; r['solver'] += ok is None; continue
        ok, C, left = one(rng, {}); r['n'] += 1; r['mixed'] += len({c.kind for c in C}) > 1; r['notB'] += any(c.kind == 'Z' and not c.isB for c in C)
        if ok == 'unstable': r['unstable'] += 1; bad.append([c.kind for c in C])
        elif ok is None: r['solver'] += 1
        elif not ok: r['no'] += 1; bad.append([c.kind for c in C])
        else: r['left'] += left
    return r, bad
if __name__ == '__main__':
    from multiprocessing import Pool
    sec = float(sys.argv[1])
    with Pool(4) as P: R = P.starmap(run, [(500 + i, sec, '') for i in range(4)] + [(900, sec/4, 'staged')])
    s = {k: sum(r[0][k] for r in R[:4]) for k in R[0][0]}
    print(f"mixed networks: {s['n']} ({s['mixed']} with several city types, {s['notB']} with a Z city violating (B)): not converged {s['no']}, linearly unstable {s['unstable']}, solver gave up {s['solver']}, Z cities outside or leaving range (3): {s['left']}")
    print('  not converged, types:', sum((r[1] for r in R[:4]), []))
    r = R[4][0]; print(f"control, immunity in 8 stages: {r['n']} runs, reported as not converged: {r['no']}")

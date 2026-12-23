"""Search for violations with strongly disordered death rates. Own code. Floating point: a hint, not a proof.
usage: attack.py {eig|low|high} seconds seed [control]
  eig   spectral abscissa of the Jacobian at the infected equilibrium, rates over up to 8 decades, open and closed cities
  low   R0 <= 1 (a third exactly 1): does y go to 0 (at R0 = 1: does 1/y grow linearly)? starts with x = 0, z = 0, tiny or huge y included
  high  R0 > 1: distance to the equilibrium at the end; y starts down to 1e-10; also cities violating (K) and (B); kinks at y*
controls: eig, high -> immunity in 8 stages (known to oscillate);  low -> R0 between 1.2 and 3. They must be flagged."""
import os, sys, time
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np
import warnings; warnings.filterwarnings('ignore')
from numba import njit
from scipy.integrate import solve_ivp, odeint
mode, seconds, seed, control = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), len(sys.argv) > 4
rng = np.random.default_rng(seed); st = 8 if control and mode != 'low' else 1
ln = lambda s, n: np.exp(s*rng.normal(size=n))


def rates(n):
    q = 10**rng.uniform(-w, w, (n, 6)) if (w := rng.choice([.5, 1, 2] + ([4] if mode == 'eig' else []))) else 0
    if control and mode != 'low': q = np.tile([1e-3, 1e-3, 1e-3, 1., .05, 0.], (n, 1))*ln(.1, (n, 6))
    q[:, 5] *= rng.random(n) < .6; cl = rng.random(n) < (.3 if n > 1 else .1)
    if not (control and mode != 'low'):
        if rng.random() < .6: q[:, 0] = q[:, 1:3].max(1)*10**rng.uniform(0, 2, n)      # susceptibles die fastest
        q[cl, :3] = 0
    else: cl[:] = False
    return q, cl


def g(y, C, kind): return np.where(kind == 0, y, np.where(kind == 1, y/(1 + C*y), np.minimum(y, 1/C)))


@njit(cache=True)
def field(s, q, W, C, kind, st):
    n = len(q); out = np.empty(n*(2 + st)); x, y = s[:n], s[n:2*n]
    for i in range(n):
        mS, mI, mR, ga, d, nu = q[i]; J = 0.; dst = d*st                              # st stages of immunity
        for j in range(n):
            J += W[i, j]*(y[j] if kind[i, j] == 0 else y[j]/(1 + C[i, j]*y[j]) if kind[i, j] == 1 else min(y[j], 1/C[i, j]))
        J *= x[i]; out[i] = mS*(1 - x[i]) - nu*x[i] + dst*s[(1 + st)*n + i] - J; out[n + i] = J - (ga + mI)*y[i]
        out[2*n + i] = ga*y[i] + nu*x[i] - (dst + mR)*s[2*n + i]
        for k in range(1, st): out[(2 + k)*n + i] = dst*s[(1 + k)*n + i] - (dst + mR)*s[(2 + k)*n + i]
    return out


def rhs(t, s, q, W, C, kind):
    if time.time() > limit[0]: raise TimeoutError
    return field(s, q, W, C, kind, st)


def jac(s, q, W, C, kind):                                                               # exact Jacobian, linear part + J
    n = len(q); mS, mI, mR, ga, d, nu = q.T; x, y = s[:n], s[n:2*n]; N = n*(2 + st); A = np.zeros((N, N)); I = np.arange(n); dst = d*st
    dg = np.where(kind == 0, 1, np.where(kind == 1, 1/(1 + C*y)**2, y < 1/C)); F = (W*g(y, C, kind)).sum(1); Jy = x[:, None]*W*dg
    A[I, I] = -mS - nu - F; A[I, N - n + I] += dst; A[:n, n:2*n] = -Jy
    A[n + I, I] = F; A[n:2*n, n:2*n] = Jy; A[n + I, n + I] -= ga + mI
    A[2*n + I, n + I] += ga; A[2*n + I, I] += nu
    for k in range(st):
        A[(2 + k)*n + I, (2 + k)*n + I] -= dst + mR
        if k: A[(2 + k)*n + I, (1 + k)*n + I] += dst
    return A


limit = [np.inf]; undecided = recheck = 0


def solve(s0, T, atol, cap=1.5):                                      # end state, or None if both stiff solvers fail or need too long
    for m in ('LSODA', 'Radau'):
        limit[0] = time.time() + cap; b = (q, W, C, kind)
        try:
            if m == 'LSODA':
                o, info = odeint(rhs, s0, [0, T], args=b, tfirst=True, rtol=1e-7, atol=atol, mxstep=10**6, full_output=True, Dfun=lambda t, s, *b: jac(s, *b))
                if info['message'].startswith('Integration successful'): return o[-1]
            else:
                o = solve_ivp(rhs, (0, T), s0, args=b, method=m, rtol=1e-7, atol=atol, t_eval=[T], jac=lambda t, s, *b: jac(s, *b))
                if o.status == 0: return o.y[:, -1]
        except (TimeoutError, ValueError, np.linalg.LinAlgError): pass


t0 = time.time(); count = flagged = dis = outside = kinks = one = 0; worst = -np.inf
while time.time() - t0 < seconds:
    n = rng.integers(1, 5); q, cl = rates(n); mS, mI, mR, ga, d, nu = q.T; a, r, e = mS + nu, ga + mI, d + mR
    with np.errstate(all='ignore'):
        x0 = np.where(cl, d/(d + nu), mS*e/(mS*e + nu*mR)); T = np.where(cl, (ga + d)/(d + nu), (d*mI + ga*mR + mI*mR)/(mS*e + nu*mR))
    W = ln(1.5, (n, n))*(rng.random((n, n)) < .5) ; W[np.arange(n), (np.arange(n) + 1) % n] += ln(1.5, n); kind = rng.integers(0, 3, (n, n))*(mode != 'high' or not control); C = np.ones((n, n))
    disorder = np.any(mS > np.minimum(mI, mR))
    if mode == 'low':
        C = ln(1.5, (n, n)); R0 = 1. if rng.random() < .33 else rng.uniform(.3, .97)
        if control: R0 = rng.uniform(1.2, 3)
        W *= R0/abs(np.linalg.eigvals(x0[:, None]*W/r)).max(); E = np.concatenate([x0, 0*x0, nu*x0/e])
        A = jac(E, q, W, C, 0*kind); gap = -np.sort(np.linalg.eigvals(A).real)[-2 if R0 == 1 else -1]; ev = np.linalg.eigvals(A).real.max()
        if cl.any(): slow = np.linalg.eigvals(A).real; slow = slow[slow < -1e-9*abs(slow).max()]; gap = -slow.max()
        x, y, z = x0*ln(1.5, n), x0/T*ln(1.5, n)*10.**rng.choice([0, -8, 2]), x0/T*ga/e*ln(1.5, n)
        x[rng.random(n) < .2] = 0; z[rng.random(n) < .2] = 0; S = (x + y + z)[cl]; x[cl] /= S; y[cl] /= S; z[cl] /= S
        Tend = 40/max(gap, 1e-12) + 40/q[q > 0].min(); nx = np.r_[x, y, z]
        ref = (x0/T); vals = []
        for TT in ([Tend, 10*Tend, 100*Tend] if R0 == 1 else [Tend]):
            end = solve(np.r_[x, y, z], TT, 1e-14*max(1, ref.max()))
            if end is None: vals = []; undecided += 1; break
            vals.append(abs(end[n:2*n]/ref).max())
        if not vals: continue
        count += 1; dis += disorder; one += R0 == 1
        fail = (vals[2] > 1e-6 and not (vals[0] > vals[1] > vals[2] and 1/vals[2] - 1/vals[1] > 3*(1/vals[1] - 1/vals[0]))) if R0 == 1 else vals[-1] > 1e-6
        flagged += fail; worst = max(worst, vals[-1]); 
        if fail and not control: print("  flag", R0, vals, gap)
        continue
    X = x0*np.where(rng.random(n) < .5, rng.random(n), 10**rng.uniform(-3, 0, n)); Y = (x0 - X)/T
    if st > 1: X = x0*rng.uniform(.2, .6, n); rho = d*st/(d*st + mR); Y = mS*(1 - X)/(r - ga*rho**st)
    Z = np.where(cl, 1 - X - Y, (ga*Y + nu*X)/e)
    if st > 1: Z = (ga*Y/(d*st + mR)*rho**np.arange(st)[:, None]).ravel()
    if np.any(Z <= 0) or np.any(Y <= 0): continue
    C = (1 if rng.random() < .5 else ln(1., (n, n)))/Y; C = np.array(np.broadcast_to(C, (n, n)))
    W *= (r*Y/X/(W*g(Y, C, kind)).sum(1))[:, None]; E = np.concatenate([X, Y, Z]); F = r*Y/X
    limit[0] = np.inf; res = abs(rhs(0, E, q, W, C, kind)).max()/abs(np.r_[r*Y, a*X]).max(); assert res < 1e-7, res
    A = jac(E, q, W, C, kind); A2 = jac(E*np.r_[np.ones(n), np.full(n, 1 - 1e-9), np.ones(n*st)], q, W, C, kind)   # both sides of the kink
    D = np.maximum(E, 1e-300); sc = lambda M: np.linalg.eigvals(M*D[None, :]/D[:, None])
    ev = np.r_[sc(A), sc(A2)]
    if cl.any(): ev = ev[abs(ev) > 1e-11*abs(ev).max()] if mode == 'high' else ev                                     # eigenvalue 0 of the fixed sum
    if mode == 'eig':
        count += 1; dis += disorder; m = ev.real.max()/abs(ev).max(); worst = max(worst, m); flagged += m > 1e-12; continue
    b = r - e; tau = (b + np.sqrt(b*b + 4*ga*d))/(2*ga); K = (ga - nu)*tau <= ga - nu + mI - mS
    with np.errstate(all='ignore'):
        L, M = d*mI + ga*mR + mI*mR, mS*e + nu*mR; B = e*M + a*r*r + ga*d*(r + a + e); eps = np.minimum(np.minimum(a, r*M/L), B/(r*r + e*e + 2*ga*d))
        P = mS/(a*X); BB = np.where(P >= 1, (F < eps*(1 + P)) & (F < 2*(eps - a + a*P)), F < 2*eps*P)
    out = np.any(~(cl | K | BB)); lam = ev.real.max()
    if control and lam <= 1e-3: continue                                        # high control: only unstable equilibria
    if not control and lam >= 0: print('  flag: unstable', lam); flagged += 1; continue
    Tend = 25/abs(lam) if not control else 3000.
    x, y, z = X*ln(1.5, n), Y*ln(1.5, n)*10.**rng.choice([0, -3, -10]), Z*ln(1.5, n*st)
    if st == 1: S = (x + y + z)[cl]; x[cl] /= S; y[cl] /= S; z[cl] /= S
    grow = np.linalg.eigvals(jac(np.r_[x0, 0*x0, np.tile(nu*x0/e, st)], q, W, C, kind)).real.max()     # start of the outbreak
    end = solve(np.r_[x, y, z], Tend + 40/q[q > 0].min() + 30/grow, 1e-14*E.min())
    if end is None: undecided += 1; continue
    dist = abs(end/E - 1).max()
    if dist > 1e-4 and not control:                                                       # recheck: tiny y must not drown in the tolerance
        recheck += 1; first = dist; end = solve(np.r_[x, y, z], 20*(Tend + 40/q[q > 0].min() + 30/grow), 1e-100, 20)
        if end is None: undecided += 1; print('  recheck failed'); continue
        dist = abs(end/E - 1).max(); print(f'  recheck with 20 times the time and tolerance 1e-100: distance {first:.1e} -> {dist:.1e}')
    count += 1; dis += disorder; outside += out; kinks += np.any((kind == 2) & (abs(C*Y - 1) < 1e-12))
    flagged += dist > 1e-4; worst = max(worst, dist)
    if dist > 1e-4 and not control: print('  flag', dist, lam, 'outside' if out else 'inside', cl.any())
print(f'{mode}{" control" if control else ""}, seed {seed}: {count} networks, flagged {flagged}, solver gave up {undecided}, worst value {worst:.1e}, some muS > min(muI, muR): {dis}'
      + (f', R0 = 1: {one}' if mode == 'low' else '') + (f', a city outside (K), (B): {outside}, kink at y*: {kinks}' if mode == 'high' else ''))

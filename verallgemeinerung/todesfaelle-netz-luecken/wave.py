"""Rotating wave in a ring of 300 pairs of cities (M_j, C_j), section 7 of SATZ.md. Floating point, no proof.
M: vaccination, extra deaths of the immune, waning immunity. C: lifelong immunity. C_{j-1} infects M_j, M_j infects C_j.
Every city runs the same periodic curve, shifted by T per pair; the unknowns are the curves of M and C and T.
usage: wave.py [name], rates from name.json (default net), start for forward.py in state_name.npz.
Route: limit model (start from ../ohne-ordnung/grenzuebergang) -> 300 pairs -> slow model -> full model -> rounded rates."""
import json, os, sys, numpy as np
from scipy.integrate import solve_ivp
from collocation import solve
here = os.path.dirname(os.path.abspath(__file__)); per = 8; m = .1995; cs = [1/3, 1.]

def limit_wave(off, n=200, c=.002847, T=1.0000468):
    q = np.load(os.path.join(here, '../ohne-ordnung/grenzuebergang/wave_start.npy')); z, P = np.exp(q[:n]), np.exp(q[n:]); pr = (np.arange(n)-1) % n
    f = lambda t, X: np.r_[m*(1-X[:n]/(X[n:][pr]*X[:n][pr])), c*(1-X[n:]*X[:n])]
    s = solve_ivp(f, (0, T), np.r_[z, P], rtol=1e-11, atol=1e-13, t_eval=(np.arange(per)+off)/per*T).y
    z, P = np.zeros(n*per), np.zeros(n*per)
    for j in range(n): i = (np.arange(per)-j*per) % (n*per); z[i] = s[j]; P[i] = s[n+j]
    return np.stack([z, P, P*z], 1)

def slow(a, b):
    """n' = m(1 - n k(ph)), P' = c(1 - P e), 0 = P e - V with e = n ph(1+b)/(ph+b), k = (1+a ph)(1+b)/((1+a)(ph+b)); a = b = 0 is the limit model"""
    def f(U, ph, c):
        n, P, V = U.T; g = ph*(1+b)/(ph+b); dg = (1+b)*b/(ph+b)**2; k = (1+a*ph)*(1+b)/((1+a)*(ph+b)); dk = (1+b)/(1+a)*(a*b-1)/(ph+b)**2; e = n*g
        J = np.zeros((len(n), 3, 3)); Jp = np.zeros((len(n), 3))
        J[:, 0, 0] = -m*k; Jp[:, 0] = -m*n*dk; J[:, 1, 0] = -c*P*g; J[:, 1, 1] = -c*e; Jp[:, 1] = -c*P*n*dg; J[:, 2, 0] = P*g; J[:, 2, 1] = e; J[:, 2, 2] = -1; Jp[:, 2] = P*n*dg
        return np.stack([m*(1-n*k), c*(1-P*e), P*e-V], 1), J, Jp
    return f

def stretch(S, n2):
    N1, N2 = len(S), n2*per; th = np.concatenate([(np.arange(N1)+x)/N1 for x in cs]); o = np.argsort(th)
    return np.stack([np.stack([np.interp((np.arange(N2)+x)/N2, th[o], np.r_[S[:, 0, k], S[:, 1, k]][o], period=1.) for k in range(3)], 1) for x in cs], 1)

def equilibrium(r, F):
    A = np.array([[r['mu']+r['nu']+F, 0, 0, -r['de']], [-F, r['ka']+r['al']+r['mu']+r['da'], 0, 0], [0, -r['al'], r['ga']+r['mu']+r['dy'], 0], [-r['nu'], -r['ka'], -r['ga'], r['de']+r['mu']+r['eta']]])
    return np.linalg.solve(A, [r['mu'], 0, 0, 0])

def full(M, F, muC, K):
    """variables a, x, y, z of M and P = x, V = a of C, all relative to equilibrium; ph = V of the preceding C; parameter c = force on C"""
    X, A, Y, Z = equilibrium(M, F); i = [1, 0, 2, 3, 4, 5]
    def f(U, ph, c):
        U = U[:, i]; B = np.zeros((6, 6)); B[0, 0] = -(M['mu']+M['nu']); B[0, 3] = M['de']*Z/X; B[1, 1] = -(M['ka']+M['al']+M['mu']+M['da']); B[2, 1] = M['al']*A/Y; B[2, 2] = -(M['ga']+M['mu']+M['dy'])
        B[3, 0] = M['nu']*X/Z; B[3, 1] = M['ka']*A/Z; B[3, 2] = M['ga']*Y/Z; B[3, 3] = -(M['de']+M['mu']+M['eta']); B[4, 4] = -muC; B[5, 5] = -K
        R = U@B.T+np.array([M['mu']/X, 0, 0, 0, c+muC, 0]); G = F*X/A; q = U[:, 4]*U[:, 1]; R[:, 0] -= F*ph*U[:, 0]; R[:, 1] += G*ph*U[:, 0]; R[:, 4] -= c*q; R[:, 5] += K*q
        J = np.tile(B, (len(U), 1, 1)); Jp = np.zeros((len(U), 6)); J[:, 0, 0] -= F*ph; J[:, 1, 0] += G*ph; Jp[:, 0] = -F*U[:, 0]; Jp[:, 1] = G*U[:, 0]
        J[:, 4, 4] -= c*U[:, 1]; J[:, 4, 1] -= c*U[:, 4]; J[:, 5, 4] += K*U[:, 1]; J[:, 5, 1] += K*U[:, 4]
        return R[:, i], J[:, i][:, :, i], Jp[:, i]
    return f

def lift(S, M, F):
    out = np.zeros(S.shape[:2]+(6,)); w = lambda ph: np.array([1+0*ph, F*ph/M['ka'], (M['nu']+F*ph)/M['de']]); w1 = w(np.array(1.))
    for s in range(2):
        n, P, V = S[:, s].T; W = w(np.roll(V, -per)); x = n*w1.sum()/W.sum(0); e = W[1]*x/w1[1]; out[:, s] = np.stack([e, x, e, W[2]*x/w1[2], P, V], 1)
    return out

def refine(S):
    N = len(S); out = np.zeros((2*N, 2, S.shape[2])); prev = S[(np.arange(N)-1) % N, 1]
    ev = lambda t: (t-1/3)*(t-1)*3*prev-t*(t-1)*4.5*S[:, 0]+t*(t-1/3)*1.5*S[:, 1]
    for h in range(2): out[h::2, 0] = ev((h+1/3)/2); out[h::2, 1] = ev((h+1)/2)
    return out

if __name__ == '__main__':
    name = sys.argv[1] if len(sys.argv) > 1 else 'net'
    quiet = dict(verb=False, clip=.4, itmax=15); S, T, c = np.stack([limit_wave(x) for x in cs], 1), 1.0000468, .002847
    S, T, h = solve(lambda U, ph: slow(0, 0)(U, ph, c), [1, 1, 0], S, T, per, 2, **quiet); print('limit model, 200 pairs: T %.7f residual %.0e' % (T, h[-1])); A = (S[:, 1, 0]**2).mean()
    go = lambda S, T, c, a, b: solve(slow(a, b), [1, 1, 0], S, T, per, 2, par=c, amp=A, **quiet)
    for n in (220, 240, 264, 284, 300): S, T, h, c = go(stretch(S, n), T, c*.99 if n > 220 else c/1.1, 0, 0)    # start values for c found by trial
    for x in np.linspace(0, .004, 9)[1:]: S, T, h, c = go(S, T, c, x, x)
    print('slow model, 300 pairs, a = b = 0.004: T %.6f c %.6f' % (T, c))
    N = json.load(open(os.path.join(here, name+'.json'))); G = {**N['M']}; C = N['C']; K = C['ka']+C['al']+C['mu']; first = True
    for x in (0, .25, .5, .75, 1):              # from milder limits of the full model to the rates of net.json
        g = lambda u, v: u**(1-x)*v**x
        G.update(mu=g(1e-6, N['M']['mu']), nu=g(6.25e8, N['M']['nu'])); F = g(2.65625e6, 3e6); muC = g(1e-8, C['mu'])
        lo, hi = 1., 1e6                        # eta such that the population of M shrinks at the slow rate m
        for _ in range(100):
            G['eta'] = (lo*hi)**.5; s = equilibrium(G, F); q = G['mu']+G['eta']*s[3]/s.sum(); lo, hi = (lo, G['eta']) if q > m else (G['eta'], hi)
        if first: S = lift(S, G, F); A = (S[:, 1, 0]**2).mean(); first = False
        S, T, h, c = solve(full(G, F, muC, K), [1]*6, S, T, per, 5, par=c, amp=A, tol=1e-9, **quiet)
    print('full model: T %.6f c %.6f eta %.1f' % (T, c, G['eta']))
    M, F = N['M'], 3e6
    for _ in range(5000): F = np.sqrt(F*N['WMC']*equilibrium(C, N['WCM']*equilibrium(M, F)[1])[1])
    sM = equilibrium(M, F); c = N['WCM']*sM[1]; sC = equilibrium(C, c); f = full(M, F, C['mu'], K); fix = lambda U, ph: f(U, ph, c)
    S, T, h = solve(fix, [1]*6, S, T, per, 5, **quiet); print('rates of %s.json, all fixed: grid %d per shift, T %.9f residual %.0e' % (name, per, T, h[-1]))
    for _ in range(2): S = refine(S); per *= 2; S, T, h = solve(fix, [1]*6, S, T, per, 5, **quiet); print('  grid %d per shift, T %.9f residual %.0e' % (per, T, h[-1]))
    n = N['pairs']; a, x, y, z, P, V = S[[(-j*per-1) % len(S) for j in range(n)], 1].T
    f1 = lambda r: 2*r['eta']*r['nu']/((b := r['de']+r['eta']+r['nu'])+np.sqrt(b*b-4*r['eta']*r['nu'])); rM = M['ka']+M['al']+M['mu']+M['da']
    print('infected / equilibrium in M at one moment: %.4f .. %.4f' % (a.min(), a.max())); print('R0 = %.3f' % np.sqrt(equilibrium(M, 0)[0]*N['WMC']*N['WCM']/(K*rM)))
    d, ga = M['de']+M['eta'], M['ga']; L = [0.]                                                                    # l1 by Newton from 0, monotone
    rh, ro = M['al']+M['ka']+M['da'], ga+M['dy']; c0 = M['eta']*rh*ro+M['de']*(M['da']*ro+M['al']*M['dy']); c1 = M['eta']*(rh+ro)+rh*ro+M['de']*(ro+M['al']+M['da']); c2 = d+rh+ro
    for _ in range(60): q = L[-1]; L.append(q+(c0-c1*q+c2*q*q-q**3)/(c1-2*c2*q+3*q*q))
    print('cities M: (I1) holds: %s, (I2+) holds: %s' % (M['ka']*(rh-ro) <= M['al']*ga, M['ka']*(d-ro) <= M['al']*ga)); print('cities M: f1 = %.4g, l1 = %.4g, so condition (M) fails; (mu+f1)/(mu+l1) = %.4g' % (f1(M), L[-1], (M['mu']+f1(M))/(M['mu']+L[-1])))
    np.savez(os.path.join(here, 'state_'+name+'.npz'), Mx=x*sM[0], Ma=a*sM[1], My=y*sM[2], Mz=z*sM[3], Cx=P*sC[0], Ca=V*sC[1], T=T)

"""Temporary measure: transmission reduced by a fraction c for D years, then back to normal.
Direct transmission J(t) = K int h l i da, cohorts moved exactly along characteristics (dt = da), SDIRK2 per cohort,
J by one predictor-corrector sweep.  Not a forecast for any real programme.
usage: massnahme.py name R0 dt horizon c1,c2,.. D1,D2,..   (c < 0: temporary increase)"""
import sys
import numpy as np
from numba import njit
from beispiele import EX
from kohorte import curve, refine

@njit(cache=True)
def step(s, i, b0, g0, w0, F0, F1, dt):
    """advance all cohorts by dt (cell k -> node k+1); F = force multiplier at start/end"""
    n = len(b0); S = np.empty(n+1); I = np.empty(n+1); S[0] = 1; I[0] = 0; G = 1-1/np.sqrt(2.)
    for k in range(n):
        x, y = s[k], i[k]; g, w = g0[k], w0[k]; c = G*dt; kk = np.zeros((2, 2))
        for q in range(2):
            F = F0+(F1-F0)*(G if q == 0 else 1.); f = b0[k]*F
            a11, a12, a21, a22 = 1+c*(f+w), c*w, -c*f, 1+c*g; det = a11*a22-a12*a21
            u = x+(dt*(1-G)*kk[0, 0] if q else 0.); v = y+(dt*(1-G)*kk[0, 1] if q else 0.)
            f1 = -f*u+w*(1-u-v); f2 = f*u-g*v
            kk[q, 0] = (a22*f1-a12*f2)/det; kk[q, 1] = (a11*f2-a21*f1)/det
        S[k+1] = x+dt*((1-G)*kk[0, 0]+G*kk[1, 0]); I[k+1] = y+dt*((1-G)*kk[0, 1]+G*kk[1, 1])
    return S, I

@njit(cache=True)
def run(s, i, b, g, w, q, K, dt, nt, t0, t1, c, every):
    out = np.empty(nt//every); J = K*(q@i)
    for m in range(nt):
        t = m*dt; f = 1-c if t0 <= t < t1 else 1.
        S, I = step(s, i, b, g, w, f*J, f*J, dt); J1 = K*(q@I)
        S, I = step(s, i, b, g, w, f*J, f*J1, dt); J1 = K*(q@I)
        s, i, J = S, I, J1
        if m % every == 0: out[m//every] = J
    return s, i, out

def setup(name, dt):
    if name == 'Tabelle 1':                     # published malaria-type rates, see malaria_tabelle.py
        n = int(round(80/dt)); a = (np.arange(n)+.5)*dt; G0 = 22.7*a*np.exp(-.0934*a)
        mu = 5.8*(2e-3+9e-2*np.exp(-2.1*a)+1e-4*np.exp(.09*a)); l = np.exp(-np.cumsum(mu)*dt); H = G0**.302*l
        q = np.zeros(n+1); q[:-1] += H*dt/2; q[1:] += H*dt/2
        return G0/G0.max(), 6/(1+11*np.exp(-.05*a)), 1/(5-4*np.exp(-.05*a)), H, q, n
    Ls, b, g, w, h = EX[name]; T = sum(Ls); n = int(round(T/dt)); mid = (np.arange(n)+.5)*dt
    k = np.searchsorted(np.cumsum(Ls), mid); k = np.minimum(k, len(Ls)-1)
    B, G, W, H = (np.array(x, float)[k] for x in (b, g, w, h))
    q = np.zeros(n+1); q[:-1] += H*dt/2; q[1:] += H*dt/2
    return B, G, W, H, q, n

def equilibrium(J, B, G, W, dt):
    s = np.ones(len(B)+1); i = np.zeros(len(B)+1)
    for _ in range(1): 
        S = [1.]; I = [0.]
        for k in range(len(B)):
            a, c = step(np.array([S[-1]]), np.array([I[-1]]), B[k:k+1], G[k:k+1], W[k:k+1], J, J, dt); S.append(a[1]); I.append(c[1])
    return np.array(S), np.array(I)

def levels(K, B, G, W, q, dt):
    Js = np.geomspace(1e-2, 50, 160); F = []
    for J in Js: F.append(K*(q@equilibrium(J, B, G, W, dt)[1])/J-1)
    F = np.array(F); r = np.where(F[:-1]*F[1:] < 0)[0]
    return [float(np.exp(np.log(Js[k])+np.log(Js[k+1]/Js[k])*F[k]/(F[k]-F[k+1]))) for k in r]

if __name__ == '__main__':
    name, R0, dt = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]); horizon = float(sys.argv[4])
    CS = [float(x) for x in sys.argv[5].split(',')]; DS = [float(x) for x in sys.argv[6].split(',')]
    B, G, W, H, q, n = setup(name, dt)
    phi0 = (q@equilibrium(1e-9, B, G, W, dt)[1])/1e-9; K = R0/phi0
    L = levels(K, B, G, W, q, dt); print(name, 'R0', R0, 'levels J', np.round(L, 4), flush=True)
    for J0 in (L[0], L[-1]):                    # stability: small shock at each outer level
        s, i = equilibrium(J0, B, G, W, dt)
        _, _, o = run(s, i*1.05, B, G, W, q, K, dt, int(horizon/dt), 0, 0, 0., int(1/dt))
        print('  start J=%.3f, 5 %% shock: last 100 years J in [%.4f, %.4f]' % (J0, o[-100:].min(), o[-100:].max()), flush=True)
    s, i = equilibrium(L[-1], B, G, W, dt)
    print('  reduction c for D years -> level at end (min..max of the last 100 years); start at the upper level')
    for c in CS:
        row = []
        for D in DS:
            _, _, o = run(s, i, B, G, W, q, K, dt, int(horizon/dt), 5., 5.+D, c, int(1/dt))
            row.append('%5.2f..%4.2f' % (o[-100:].min(), o[-100:].max()))
        print(f'  c={c:.0%}', ' '.join(row), flush=True)

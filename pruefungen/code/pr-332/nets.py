"""Pruefer, PR 332, Satz 1 im Netz: drei Staedte, beliebige lambda_ij (1-3 schmale oder breite Stoesse mit zufaelliger Verzoegerung), P_i = Mischung von Exponentialen
(Risiko faellt), auch mit Sprung bei 0. Start: fast alle empfaenglich, Infektion nur in Stadt 1. Misst Schwankung am Ende UND Abstand zum vorhergesagten Gleichgewicht (des diskreten Schemas)
J_i=(1-T_i J_i)(RJ)_i. Kontrolle: gleicher Aufbau, P_i = 12 Stufen hintereinander (Risiko steigt), alle Verzoegerungen durch 5 geteilt. Gleitkomma."""
import numpy as np, sys
def run(kind, B, seed, N=120000, h=.01, n=3):
    r = np.random.default_rng(seed); M = 6
    if kind == 'mix':
        w = r.dirichlet(np.full(M, .5), (B, n)); d = np.exp(r.uniform(-2.5, 3, (B, n, M)))
        sc = r.uniform(.3, 1, (B, n, 1)); w *= np.where(r.random((B, n, 1)) < .3, sc, 1)       # Rest: sofort wieder empfaenglich
    else:
        M = 12; d = 12/np.exp(r.uniform(.5, 2, (B, n, 1)))*np.ones(M)
    dec = np.exp(-d*h)
    ex = r.random((B, n, n)) < .5; ex |= np.roll(np.eye(n, dtype=bool), 1, 1)[None]             # Kreis: irreduzibel
    lag = np.exp(r.uniform(np.log(.03), np.log(8), (B, n, n, 3))); lag /= 1 if kind == 'mix' else 5; wid = lag*np.exp(r.uniform(-3, -.1, lag.shape)); a = r.random(lag.shape)*(r.random(lag.shape) < .6)+1e-3
    a *= ex[..., None]; L1 = np.maximum((lag-wid)/h, 1).astype(int); L2 = np.maximum(((lag+wid)/h).astype(int), L1+1)
    R = a.sum(-1); rho = np.abs(np.linalg.eigvals(R)).max(-1); R0 = 1+np.exp(r.uniform(-2.5, 3.4, B)); a *= (R0/rho)[:, None, None, None]; R = a.sum(-1)
    H = int(L2.max())+2; C = np.zeros((H+N+1, B, n)); V = np.zeros((B, n, M)); eps = 10.**r.uniform(-8, -1, B)
    b = np.arange(B)[:, None, None, None]; j = np.arange(n)[None, None, :, None]; out = []
    coef = a/((L2-L1)*h)
    for k in range(H):                     # C = kumulierte Neuansteckungen; Vorgeschichte: kurzer Stoss in Stadt 1
        C[k+1] = C[k]; 
        if k > H-60: C[k+1, :, 0] += eps/60
    V[:, 0, 0] = eps
    for t in range(H, H+N):
        F = (coef*(C[t-L1+1, b, j]-C[t-L2+1, b, j])).sum((2, 3))
        if kind == 'mix':
            V *= dec; S = 1-V.sum(-1); J = S*-np.expm1(-F*h); V += w*J[..., None]
        else:
            fl = V*(1-dec); V -= fl; V[..., 1:] += fl[..., :-1]; S = 1-V.sum(-1); J = S*-np.expm1(-F*h); V[..., 0] += J
        C[t+1] = C[t]+J
        if t >= H+N-6000 or (t > H+N//2-6000 and t < H+N//2): out.append(J/h)
    out = np.array(out); m = len(out)//2; q = h*dec/(1-dec); T = (w*q).sum(-1) if kind == 'mix' else (h/(1-dec)).sum(-1)-h
    e = np.full((B, n), .1)/T
    for _ in range(20000): g = -np.expm1(-h*np.einsum('bij,bj->bi', R, e))/h; e = .5*e+.5*g/(1+T*g)
    amp = lambda x: ((x.max(0)-x.min(0))/e).max(-1)
    return amp(out[:m]), amp(out[m:]), np.abs(out[-1]/e-1).max(-1), R0
from multiprocessing import Pool
def one(a): return run(*a)
for kind in ('mix', 'chain'):
    with Pool(4) as p: res = p.map(one, [(kind, 125, s) for s in range(4)]); A1, A2, D, R0 = map(np.concatenate, zip(*res))
    print(kind, 'Netze', len(A2), ' Schwankung Ende < 1e-3:', (A2 < 1e-3).sum(), ' sonst kleiner als zur Halbzeit*0.7:', ((A2 >= 1e-3) & (A2 < .7*A1)).sum(), ' nicht fallend:', ((A2 >= 1e-3) & (A2 >= .7*A1)).sum(),
          ' groesste Schwankung', A2.max().round(4), ' Abstand zum Gleichgewicht: Median %.2g, groesster %.2g' % (np.median(D), D.max()), ' R0 %.2f..%.1f' % (R0.min(), R0.max()), flush=True)

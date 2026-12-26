"""Reviewer's own simulation of (3.5) as renewal equations for gamma = 1 on [zeta, inf), all starts allowed by 4.1(iii)
(fraction i0 infected with age xi, rest fully susceptible). Trapezoidal in n = S F."""
import numpy as np
def run(lam, sur, lam0, sur0, i0, T, h=.02):
    """lam mean infectivity, sur P(zeta>t); lam0, sur0 the same for the initially infected."""
    N = int(T/h)+1; t = h*np.arange(N)
    l, s = lam(t), sur(t); F0, S0 = i0*lam0(t), 1-i0*sur0(t)
    n = np.zeros(N); F = np.zeros(N); S = np.zeros(N); F[0], S[0] = F0[0], S0[0]; n[0] = S[0]*F[0]
    L = np.nonzero((l > 1e-14) | (s > 1e-14))[0].max()+1
    lr, sr = l[1:L+1][::-1], s[1:L+1][::-1]
    for k in range(1, N):
        a = max(0, k-L); q = n[a:k].copy()
        if a == 0: q[0] *= .5
        m = k-a; f = F0[k]+h*(lr[-m:]@q); g = S0[k]-h*(sr[-m:]@q)
        x = n[k-1]
        for _ in range(30): x = (f+h/2*l[0]*x)*(g-h/2*s[0]*x)
        n[k] = x; F[k] = f+h/2*l[0]*x; S[k] = g-h/2*s[0]*x
    return t, S, F
def rep(nm, r, Fs, T):
    t, S, F = r; o = t > T-60
    print(f"{nm}: F last 60 units min {F[o].min():.4f} max {F[o].max():.4f}, equilibrium {Fs:.4f}; min F over t>20: {F[t>20].min():.2e}; min S {S.min():.4f}", flush=True)
E_ = np.exp; H = lambda x: (x > 0)+.5*(np.abs(x) < 1e-9)
# A (K1): eta Exp(1), then immunity 10, R0 = 2, xi = 0
surA = lambda t: np.where(t < 10, 1., E_(-np.clip(t-10, 0, None)))
for i0 in (.01, .5, 1.): rep(f"A exp + 10, R0 2, i0 {i0}", run(lambda t: 2*E_(-t), surA, lambda t: 2*E_(-t), surA, i0, 900), 1/11, 900)
# control: exponential immunity (classical SIRS, known globally stable), mean 10
r = .1; surC = lambda t: (E_(-r*t)-r*E_(-t))/(1-r)
rep("control exp + exp(10), R0 2, i0 0.5", run(lambda t: 2*E_(-t), surC, lambda t: 2*E_(-t), surC, .5, 400), 1/11, 400)
# B (K2): infectious exactly 1, zeta 6, R0 = 2, xi uniform on [0,1]
l = lambda t: 2*H(1-t); s = lambda t: H(6-t); l0 = lambda t: 2*np.clip(1-t, 0, 1); s0 = lambda t: np.clip(6-t, 0, 1)
for i0 in (.01, .5, .99): rep(f"B 1 + 5, R0 2, i0 {i0}", run(l, s, l0, s0, i0, 500), 1/6, 500)
rep("B, everybody infected at start (section 1, S(0)=0)", run(l, s, l0, s0, 1., 100), 1/6, 100)

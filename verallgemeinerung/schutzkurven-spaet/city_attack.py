"""Attack on the open question (SATZ.md, section 5): can one city pass on a more restless wave than it receives, Q(y) > Q(f), Q(v) = ln<v> - <ln v>?
Limit of very long immunity (gamma*T large, y slow): f ~ y/x, x = 1 - P*y (y rescaled).  Minimises (Q(f) - Q(y))/Q(y) over periodic y with 16 harmonics by gradient descent, then recomputes on a 16 times finer grid.
Negative = violation.  x stays above 0.1, so waves that nearly exhaust the susceptibles are not covered.  Usage: city_attack.py K curves seed  (curves with rising risk, E h(D) = K h(0))"""
import sys, numpy as np
from scipy.optimize import minimize
from hazard_rule import rescale
N, B, LEV = 128, 16, .9

def P_of(h, s):
    e = np.r_[0, s]; c = np.r_[0, np.cumsum(h[:-1]*np.diff(e))]
    return lambda t: np.exp(-(c[(j := np.searchsorted(e, t, 'right')-1)]+h[j]*(t-e[j])))
def hat(P, tau, M, over):                                     # P^ at the harmonics of period tau
    n = M*over; t = np.arange(n)*tau/n; S = sum(P(t+k*tau) for k in range(int(45/tau)+2)); S[0] -= .5
    return (np.fft.fft(S)*tau/n)[np.fft.fftfreq(M, 1/M).astype(int)]
def wave(c, M): a = np.zeros(M//2+1, complex); a[1:B+1] = c[:B]+1j*c[B:2*B]; return np.fft.irfft(a, M)*M/2
def value(c, H, M):
    l = wave(c, M); u = np.exp(l-l.max()); Z = np.fft.ifft(np.fft.fft(u)*H).real; x = 1-LEV/(1+np.exp(-c[-1]))*Z/Z.max(); A = (u/x).mean()
    return (np.log(A/u.mean())+np.log(x).mean())/(np.log(u.mean())-np.log(u).mean())
def objective(c, H):
    l = wave(c, N); m = l.max(); u = np.exp(l-m); Eu = u.mean(); Zu = np.fft.ifft(np.fft.fft(u)*H).real; Zm = Zu.max(); lev = LEV/(1+np.exp(-c[-1])); J = lev/Zm; x = 1-J*Zu
    A = (u/x).mean(); val = np.log(A/Eu)+np.log(x).mean(); q = np.log(Eu)-(l-m).mean(); gx = (-u/x**2/A+1/x)/N; gu = (1/x/A-1/Eu)/N
    gZ = -J*gx; gZ[np.argmax(Zu)] -= (gZ*Zu).sum()/Zm; gu = gu+np.fft.ifft(np.fft.fft(gZ)*np.conj(H)).real; gl = gu*u; gl[np.argmax(l)] -= gl.sum()
    gl = gl/q-val/q**2*(u/Eu-1)/N; G = np.fft.rfft(gl)[1:B+1]; return val/q, np.r_[G.real, G.imag, -(gx*Zu).sum()/Zm*lev*(1-lev/LEV)/q]

if __name__ == '__main__':
    K, count, seed = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = np.random.default_rng(seed); bad = done = 0; worst = np.inf; size = 0
    while done < count:
        J = rng.integers(1, 5); s = np.sort(rng.exponential(size=J))*rng.choice([.1, .3, 1]); h = rescale(1+np.r_[0, np.cumsum(rng.exponential(size=J))], s, K)
        if h is None: continue
        P = P_of(h, s); done += 1; best = np.inf
        for tau in s[-1]*rng.uniform(.5, 2.5, 4):
            tau = max(tau, .1); H = hat(P, tau, N, 16); Hf = hat(P, tau, 16*N, 2)
            for _ in range(2):
                c = np.r_[rng.normal(size=2*B)*rng.choice([.05, .3, 1])/np.tile(np.arange(1, B+1), 2)**rng.choice([.5, 1, 2]), rng.normal()*2]
                r = minimize(objective, c, args=(H,), jac=True, method='L-BFGS-B', bounds=[(-2, 2)]*(2*B)+[(-2.5, 8)], options=dict(maxiter=120)); v = value(r.x, Hf, 16*N)
                size = max(size, np.ptp(wave(r.x, N))); best = min(best, v)
        bad += best < -1e-9; worst = min(worst, best)
    print(f'E h(D) = {K} h(0), seed {seed}: {count} curves, violated for {bad}, smallest (Q(f)-Q(y))/Q(y) = {worst:.2e}, deepest wave found max/min = e^{size:.0f}')

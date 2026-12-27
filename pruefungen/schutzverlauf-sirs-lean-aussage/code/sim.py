"""Own simulation of the model in lean/SIRS/InfectionAge/Statement.lean. No error bounds: a hint, not a proof.
Time step h; infections x = S F of one step, stages y, z by exact exponentials, F = F0 + kernel * x.
Prints the largest relative distance of F from endemicF over early and late windows of the run."""
import numpy as np
h = 0.01
def run(c, d, m, pulses, R0, y0, z0, F0, T, stages=None):
    """pulses: (start, end, weight) of lam relative to stillProtected; stages: control with n equal stages instead of two."""
    n = int(max(p[1] for p in pulses)/h) + 1; a = np.arange(1, n+1)*h
    P = np.exp(-c*a) + (c*a*np.exp(-c*a) if c == d else c*(np.exp(-c*a)-np.exp(-d*a))/(d-c))
    K = sum(w*((a > s) & (a <= e)) for s, e, w in pulses)*P*np.exp(-m*a)
    K *= R0/(K.sum()*h); idx = np.nonzero(K)[0]; lo, hi = idx[0], idx[-1]+1; Kr = K[lo:hi][::-1]*h
    rates = [c, d] if stages is None else [stages/(1/c+1/d)]*stages
    M = np.diag([-(r+m) for r in rates]) + np.diag(rates[:-1], -1); w, V = np.linalg.eig(M) if len(set(rates)) == len(rates) else (None, None)
    from scipy.linalg import expm
    E = expm(M*h); half = expm(M*h/2)[:, 0]
    dur = -np.linalg.solve(M, np.eye(len(rates))[:, 0]).sum(); target = (R0-1)/dur
    N = int(T/h); x = np.zeros(N + hi + 1); v = np.zeros(len(rates)); v[0] = y0; v[1] = z0; F = np.zeros(N); S = np.zeros(N)
    for k in range(N):                                        # x[k+hi] is the rate of infection in step k
        F[k] = F0(k*h) + Kr @ x[k:k+hi-lo]
        S[k] = 1 - v.sum()
        x[k+hi] = S[k]*(1-np.exp(-F[k]*h))/h
        v = E @ v + half*x[k+hi]*h
    q = N//10; dev = [np.abs(F[i:i+q]/target-1).max() for i in (q, 5*q, 9*q)]
    return target, dev, S[-q:].min(), S[-q:].max(), S.min()
exp0 = lambda t: .01*np.exp(-t); ext = lambda t: 5/(1+t)**2; late = lambda t: 1e-6*(5 < t < 5.05)
cases = [
 ("classical-like, broad",          1, 1, 0, [(0, 8, 1)], 3, .01, 0, exp0, 400),
 ("one narrow pulse after latency", 1, 1, 0, [(2, 2.2, 1)], 3, .01, 0, exp0, 1500),
 ("narrow pulse, large R0",         1, 1, 0, [(2, 2.2, 1)], 15, .01, 0, exp0, 1500),
 ("two pulses, long protection",    1, .1, 0, [(1, 1.1, 1), (6, 6.2, 2)], 4, .3, .7, exp0, 3000),
 ("all protected, tiny late F0",    1, 1, 0, [(1, 1.5, 1)], 2, 1, 0, late, 1500),
 ("nobody infected before, F0 from outside", 1, .5, 0, [(1, 1.5, 1)], 2, 0, 0, ext, 1500),
 ("births and deaths",              .5, .1, .05, [(1, 1.3, 1)], 3, .1, .2, exp0, 1500),
 ("R0 near 1",                      1, .2, .01, [(1, 1.5, 1)], 1.1, .1, .2, exp0, 1500)]
for name, *r in cases:
    t, dev, a, b, s = run(*r)
    print(f"{name:42s} F*={t:.4f} deviation {dev[0]:.1e} {dev[1]:.1e} {dev[2]:.1e}  S late {a:.4f}..{b:.4f} (1/R0={1/r[4]:.4f}) min S {s:.1e}")
print("control, protection in 20 equal stages of total mean 2 (outside the theorem), must not settle:")
# the delay D of a narrow pulse and R0 that make the characteristic equation 1 + F* P^(iw) = exp(-i w D) solvable
W = np.linspace(.5, 3, 500); Ph = (1-(1+1j*W/10)**-20)/(1j*W); ok = Ph.real < 0
Fs = -2*Ph.real/np.abs(Ph)**2; D = (-np.angle(1+Fs*Ph)) % (2*np.pi)/W; k = np.argmax(np.where(ok & (D < 1.8), Fs, 0))
for f in (1, 1.5, 3):
    R = 1+2*Fs[k]*f
    t, dev, a, b, s = run(1, 1, 0, [(D[k]-.05, D[k]+.05, 1)], R, .1, 0, exp0, 1500, stages=20)
    print(f"  w={W[k]:.2f} pulse at {D[k]:.2f} R0={R:.2f}: deviation {dev[0]:.1e} {dev[1]:.1e} {dev[2]:.1e}  S late {a:.4f}..{b:.4f}")
    t, dev, a, b, s = run(1, 1, 0, [(D[k]-.05, D[k]+.05, 1)], R, .1, 0, exp0, 1500)
    print(f"  the same pulse and R0 with two stages (inside the theorem): deviation {dev[0]:.1e} {dev[1]:.1e} {dev[2]:.1e}  S late {a:.4f}..{b:.4f}")
# Bernstein form of (1-f)/(z f) with deaths, used for the inequality (*): (z+D+c)/(m z+C D), C=c+m, D=d+m
rng = np.random.default_rng(1); w = 9
for _ in range(20000):
    c, d = 10**rng.uniform(-3, 3, 2); m = 10**rng.uniform(-3, 3)*rng.integers(0, 2); C, D = c+m, d+m
    w = min(w, (C*D - m*(D+c))/(c*d)); 
print("smallest (CD - m(D+c))/(cd) =", round(w, 4), "(must be 1, then the function is increasing and concave)")

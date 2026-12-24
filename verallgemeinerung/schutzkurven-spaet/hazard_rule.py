"""Rising risk h of losing protection, P = exp(-int h).  Rule (SATZ.md, section 2): E[h(D)] <= 2 h(0) implies Re P^(iw) > 0 for all w.
Part 1: random rising step functions h, exact formula for P^.  Part 2: thresholds gamma*T above which some contact rate makes one city unstable.  Part 3: constant extra risk that repairs a bad curve."""
import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaincc, gamma
rng = np.random.default_rng(1)

def curve(h, s):                                             # h[0] on [0,s1), h[1] on [s1,s2), ...
    P = np.exp(-np.concatenate([[0], np.cumsum(h[:-1]*np.diff(np.r_[0, s]))])); return P[1:], np.diff(h)
def mean_risk_at_loss(h, s): P, dh = curve(h, s); return h[0]+(P*dh).sum()
def re_hat(h, s, w):
    P, dh = curve(h, s); l = 1j*w[:, None]; return (1/(1j*w+h[0])+(np.exp(-l*s)*P*(1/(l+h[1:])-1/(l+h[:-1]))).sum(1)).real
def rescale(h, s, K):                                        # stretch the increments so that E h(D) = K h(0)
    f = lambda a: mean_risk_at_loss(h[0]+a*(h-h[0]), s)-K*h[0]; b = 1.
    while f(b) < 0 and b < 1e6: b *= 2
    return h[0]+brentq(f, 0, b)*(h-h[0]) if f(b) > 0 else None

def part1(K, count=2000):
    worst = np.inf; neg = bnd = tot = 0
    while tot < count:
        J = rng.integers(1, 7); s = np.sort(rng.exponential(size=J)*rng.choice([.01, .1, 1])); h = 1+np.r_[0, np.cumsum(rng.exponential(size=J)**rng.choice([1, 3]))]
        h = rescale(h, s, K)
        if h is None: continue
        w = np.concatenate([np.geomspace(1e-2, 1e4, 4000), np.pi/s, 3*np.pi/s]); v = re_hat(h, s, w)*(1+w**2); tot += 1
        worst = min(worst, v.min()); neg += v.min() < 0; bnd += v.min() < 2-K-1e-9
    return neg, bnd, worst

t = np.linspace(0, 40, 80001); dt = t[1]; wgt = np.full(t.size, dt); wgt[0] = wgt[-1] = dt/2
def low(P, T, e=0., top=14):                                        # min over w of Re P^(e+iw), by quadrature, refined twice
    q = P*np.exp(-e*t)*wgt; k = q > 1e-18; tt, q = t[k], q[k]; g = lambda w: np.array([np.cos(a*tt)@q for a in w]); w = np.linspace(.3, top, 10*top)/T
    for _ in range(3): v = g(w); i = v.argmin(); w = np.linspace(w[max(i-1, 0)], w[min(i+1, w.size-1)], 25)
    return v.min()

if __name__ == '__main__':
    for K in (1.5, 2.0, 2.1, 2.5, 4): n, b, w = part1(K); print(f'E h(D) = {K} h(0): Re P^ < 0 for {n} of 2000 curves, below the proven bound (2-K) h0/(w^2+h0^2): {b}, smallest (w^2+h0^2) Re P^/h0 = {w:.4f}')
    print('single jump, E h(D) = 2.02 h(0):', sum((re_hat(h, s, np.pi*(2*np.arange(400)+1)/s) < 0).any() for s in (rng.exponential(size=(500, 1))) for h in [rescale(np.array([1., 2.]), s, 2.02)] if h is not None), 'negative of', 500)
    print('\nthreshold of gamma*T (T mean duration = 1), cv = standard deviation / mean of the duration')
    fam = [(f'gamma, shape {k}', gammaincc(k, k*t), k**-.5) for k in (2, 2.5, 3, 4, 5, 6, 10, 20)]
    for k in (2, 2.5, 3, 4): m = gamma(1+1/k); fam.append((f'Weibull, shape {k}', np.exp(-(t*m)**k), (gamma(1+2/k)/m**2-1)**.5))
    for a in (.1, .25, .5, .75): fam.append((f'certain for {a} of the mean, then constant risk', np.where(t < a, 1, np.exp(-(t-a)/(1-a))), 1-a))
    for r in (3, 5, 10, 30):                                  # risk jumps from h0 to r h0 when half have lost protection
        T = .5+.5/r; h = r*T; s = np.log(2)/T; P = np.where(t < s, np.exp(-T*t), .5*np.exp(-h*(t-s))); fam.append((f'risk jumps {r}-fold at half loss, E h(D)/h0 = {1+(r-1)/2}', P, (2*(t*P)@wgt-1)**.5))
    for n, P, cv in fam: m = low(P, 1, top=90 if 'risk' in n else 14); print(f'  {n}: cv {cv:.2f}, min Re P^/T {m:.5f}, threshold {"none" if m > -1e-7 else format(-1/m, ".1f")}')
    print('  fixed duration: cv 0.00, threshold 4.6 (immunstufen/SATZ.md)')
    print('\nsmallest constant extra risk e that makes Re P^ >= 0, as share of all losses caused by it')
    for k in (3, 4, 6, 10, 20):
        P = gammaincc(k, k*t); e = brentq(lambda e: low(P, 1, e)+1e-9, 1e-4, 60, xtol=1e-4); print(f'  gamma, shape {k}: e = {e:.3f}/T, share {e*(P*np.exp(-e*t))@wgt:.2f}')

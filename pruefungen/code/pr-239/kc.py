"""Own computation of k_c(beta): no envelope. For a two-point pressure (q1 with weight w, q2) the gain
N(k) = -int g dmu at zeta = zeta_k(m) is taken directly from v, phi (not from formula (3)); k_c = inf of the k with N(k) > 0."""
import numpy as np
from scipy.optimize import brentq, minimize, minimize_scalar
def gain(k, b, f1, w, f2):
    # equilibrium zeta of fast switching between f1 (weight w) and f2: D1=1, a=k b, B=1-b
    a = k*b; B = 1-b; F = np.array([f1, f2]); W = np.array([w, 1-w])
    p = 1/(b+B*F); v = F*p                      # per unit zeta
    z = (a+B)/(a*(W@p)+B*(W@v)); p = p*z; v = v*z
    # h(v)-h(phi) = v-phi-ln p
    return W@(v-F-np.log(p))
def kmin(b, f1, w, f2, kmax=1e9):
    if gain(kmax, b, f1, w, f2) <= 0: return kmax*10
    return np.exp(brentq(lambda l: gain(np.exp(l), b, f1, w, f2), 0, np.log(kmax)))
def kc(b, seed=0):
    rng = np.random.default_rng(seed); best = (np.inf,)
    ob = lambda t: np.log(kmin(b, np.exp(t[0]), 1/(1+np.exp(-t[1])), np.exp(t[2])))
    for _ in range(12):
        x0 = [rng.uniform(-3, 0), rng.uniform(-1, 2), rng.uniform(-14, -8)]
        r = minimize(ob, x0, method='Nelder-Mead', options=dict(maxiter=4000, maxfev=4000, xatol=1e-9, fatol=1e-13))
        if r.fun < best[0]: best = (r.fun, r.x)
    return np.exp(best[0]), best[1]
if __name__ == '__main__':
    for b in (1e-6, 1e-3, .01, .02, .05, .1, .2, .3, 1/3, .4):
        k, x = kc(b); print(f'beta {b:.4g} k_c {k:.6g} f1 {np.exp(x[0]):.4f} w {1/(1+np.exp(-x[1])):.4f} f2 {np.exp(x[2]):.1e}', flush=True)
    r = minimize_scalar(lambda l: kc(np.exp(l), 1)[0], bounds=(np.log(.008), np.log(.05)), method='bounded', options=dict(xatol=1e-4))
    print('min', r.fun, np.exp(r.x))
    # measures with 2 to 5 points, random
    rng = np.random.default_rng(3); lo = np.inf
    def g3(k, b, F, W):
        a = k*b; B = 1-b; p = 1/(b+B*F); v = F*p; z = (a+B)/(a*(W@p)+B*(W@v)); return W@(v*z-F-np.log(p*z))
    m = -1
    for _ in range(400000):
        b = np.exp(rng.uniform(np.log(1e-5), np.log(1/3))); n = rng.integers(2, 6); F = np.exp(rng.choice([1, 3, 10])*rng.normal(size=n)); W = rng.dirichlet(np.ones(n))
        m = max(m, g3(22.5, b, F, W))
    print('random measures, k=22.5: largest gain', m)
    m = -1
    for _ in range(400000):
        b = np.exp(rng.uniform(np.log(1e-5), 0)); n = rng.integers(2, 6); F = np.exp(rng.choice([.1, 1, 3, 10])*rng.normal(size=n)); W = rng.dirichlet(np.ones(n))
        k = np.exp(rng.uniform(-8, 0)) if rng.random() < .5 or b < 1/3 else np.exp(rng.uniform(0, 15))
        m = max(m, g3(k, b, F, W))
    print('k<1 any beta, or k>1 with beta>1/3: largest gain', m)

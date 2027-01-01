"""Reviewer search for a counterexample to (*) (floating point, a hint only). Other route than check.py: J = |q|^2 with q a
trigonometric polynomial, P*J is exact on the grid (Fourier multiplier of P), and the excess is MINIMISED over the course, the
period, the depth min S, the rates and the weights. Objective: excess / variance of ln S. Same search for the controls."""
import sys, numpy as np
from scipy.optimize import minimize
K, N = 6, 4096; rng = np.random.default_rng(7); k = np.arange(2*K+1)
def phat_mix(x, m, w):
    g = 10**np.clip(x[:m], -4, 3); p = 10**np.clip(x[m:2*m], -6, 0); p = p/p.sum()
    return (1 + sum(pi/(gi+1j*w) for pi, gi in zip(p, g)))/(1+1j*w), (g, p)
def phat_gamma(x, shape, w):
    g = 10**np.clip(x[0], -4, 3); z = 1j*w; D = (1+z/g)**(-shape)       # transform of the density of D, mean shape/g
    out = np.full(len(w), 1+shape/g, complex); nz = w > 0; out[nz] = (1 - D[nz]/(1+z[nz]))/z[nz]; return out, (g,)
def course(v, kind, m, n=N):
    c = v[:2*K+2].view(complex) if v[:2*K+2].flags.contiguous else v[:2*K+2].copy().view(complex)
    L = 10**np.clip(v[2*K+2], -2, 5); eps = 10**np.clip(v[2*K+3], -5, -.05); w = 2*np.pi*k/L
    q = np.zeros(n, complex); q[:K+1] = c; J = np.abs(np.fft.fft(q))**2; h = np.fft.fft(J)[:2*K+1]/n
    P, par = phat_mix(v[2*K+4:], m, w) if kind == 'mix' else phat_gamma(v[2*K+4:], m, w)
    full = np.zeros(n//2+1, complex); full[:2*K+1] = h*P; C = np.fft.irfft(full, n)*n
    scale = (1-eps)/C.max(); return J*scale, 1 - C*scale, par, L
def excess(v, kind, m, n=N):
    J, S, *_ = course(v, kind, m, n); l = np.log(S); return np.log((J/S).mean()) + l.mean() - np.log(J.mean()), l.var(), (J/S).mean()/J.mean()
def obj(v, kind, m):
    e, var, _ = excess(v, kind, m); return e/(var+1e-9)
def run(name, kind, m, starts, npar):
    best, neg, evals, top = (9e9,), 0, 0, 0
    for _ in range(starts):
        v = np.r_[rng.normal(size=2*K+2), rng.uniform(-1, 4), rng.uniform(-5, -.3) if rng.random() < .5 else rng.uniform(-.3, -.05), rng.uniform(-4, 2, npar)]
        if kind == 'mix': v[2*K+4+m:] = rng.uniform(-5, 0, m)
        o = minimize(obj, v, args=(kind, m), method='L-BFGS-B', options=dict(maxiter=60)); evals += o.nfev
        e, var, inv = excess(o.x, kind, m, 8*N); top = max(top, inv)
        if var > 1e-4:
            neg += e < -1e-7
            if e/var < best[0]: best = (e/var, e, var, inv, course(o.x, kind, m)[2:])
    print(f"{name}: {starts} minimisations, {evals} courses, negative at 8x finer grid: {neg}, largest 1/rho {top:.1e}")
    print(f"   smallest excess/var(ln S) {best[0]:.4f} at excess {best[1]:.3e}, var {best[2]:.2e}, 1/rho {best[3]:.2f}, parameters", *best[4], flush=True)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 20
np.set_printoptions(precision=3)
for m in (1, 2, 4): run(f"mixture of {m} rates", 'mix', m, n, 2*m)
for sh in (3, 2.5): run(f"control, D gamma with shape {sh}", 'gamma', sh, n, 1)

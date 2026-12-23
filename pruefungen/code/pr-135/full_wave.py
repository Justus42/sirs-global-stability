"""Floating point cross check, no proof: Newton for the wave of the FULL model (1) with the rates of section 3 at moderate eps,
unknowns p_M, p_C, phi (Fourier coefficients) and the period. Expected: the wave exists and its distance to the limit wave is of order eps.
usage: full_wave.py xbar.npz H eps ..."""
import sys

import numpy as np
from numpy.linalg import norm, solve

m, c, n = 39.9, 0.5694, 200
d = np.load(sys.argv[1]); H = int(sys.argv[2]); k = np.arange(-H, H+1); N = 2*H+1; G = 8*H
idx = k % G


def val(x): z = np.zeros(G, complex); z[idx] = x; return np.fft.ifft(z).real*G
def cof(y): return (np.fft.fft(y)/G)[idx]


def pad(x): q = len(x)//2; return x[q-H:q+H+1] if q >= H else np.pad(x, H-q)


S = np.exp(2j*np.pi*k/n); j = k[:, None]-k[None, :]; ok = abs(j) <= H; j = np.clip(j+H, 0, 2*H)
T = lambda x: np.where(ok, x[j], 0)
one = (k == 0)*1.
a, v, P = (val(pad(d[q])) for q in 'avP'); phi0 = 1/val(S*cof(P*a)); lam0 = float(d['lam'])
g = np.conj(2j*np.pi*k*cof(phi0))
for eps in map(float, sys.argv[3:]):
    M = (1/eps, 1/(2*m*eps**2), 1/(2*m*eps**2)-1, 1/eps, 1/eps); C = (eps**2, c+eps, eps, 1/eps, 1.)
    x = np.r_[cof(v/phi0), cof(1/P), cof(phi0), lam0].astype(complex)
    for it in range(9):
        p1, p2, ph, lam = x[:N], x[N:2*N], x[2*N:3*N], x[-1].real
        D = 2j*np.pi*k/lam; dD = -D/lam
        J = np.zeros((3*N+1, 3*N+1), complex); r = np.zeros(3*N+1, complex)
        def lay(q): A, F, B, rr, e = q; hv, hu = rr/(D+rr), e/(D+e); return A, F, B, hv, hu, -hv*dD/(D+rr), -hu*dD/(D+e)
        A, F, B, hv, hu, dv, du = lay(M); Tp, Tf = T(p1), T(ph); w = Tf@p1; K1 = 1-B/F*hu*hv
        r[:N] = (D+A)/F*p1+K1*w-(A+F-B)/F*one; J[:N, :N] = np.diag((D+A)/F)+K1[:, None]*Tf; J[:N, 2*N:3*N] = K1[:, None]*Tp
        J[:N, -1] = dD/F*p1-B/F*(du*hv+hu*dv)*w
        v1 = hv*w; V1p, V1f, V1l = hv[:, None]*Tf, hv[:, None]*Tp, dv*w
        A, F, B, hv, hu, dv, du = lay(C); Tq, Tv = T(p2), T(v1); w = Tv@p2; K2 = F-B*hu*hv
        r[N:2*N] = (D+A)*p2+K2*w-(A+F-B)*one; X = K2[:, None]*Tq
        J[N:2*N, N:2*N] = np.diag(D+A)+K2[:, None]*Tv; J[N:2*N, :N] = X@V1p; J[N:2*N, 2*N:3*N] = X@V1f
        J[N:2*N, -1] = dD*p2-B*(du*hv+hu*dv)*w+X@V1l
        s = S*hv; Y = s[:, None]*Tq
        r[2*N:3*N] = ph-s*w; J[2*N:3*N, N:2*N] = -s[:, None]*Tv; J[2*N:3*N, :N] = -Y@V1p; J[2*N:3*N, 2*N:3*N] = np.eye(N)-Y@V1f
        J[2*N:3*N, -1] = -S*dv*w-Y@V1l
        J[-1, 2*N:3*N] = g; r[-1] = g@(ph-cof(phi0))
        dx = solve(J, r); x = x-dx
        if norm(dx) < 1e-9: break
    f = val(x[2*N:3*N]); y = [val(x[:N]).min(), val(x[N:2*N]).min(), f.min()]
    print('eps %.0e: %d steps, last step %.1e, residual before it %.1e, period %.9f, max|phi-phi0| %.3e (= %.3g eps), phi in [%.4f, %.4f], all positive %s' %
          (eps, it+1, norm(dx), norm(r), x[-1].real, abs(f-phi0).max(), abs(f-phi0).max()/eps, f.min(), f.max(), min(y) > 0), flush=True)

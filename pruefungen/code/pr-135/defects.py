"""Attack on steps 1 and 2 of section 5: solves the full model (1) for given inputs (Fourier-Galerkin, 60 random inputs per eps) and compares
the true defects rho1, rho2, theta, v, p with the bounds of section5.chain, with c1, c2, L taken from the input itself. Floating point, a hint only."""
import numpy as np
from flint import arb, ctx

from section5 import chain
ctx.prec = 100
m, c = 39.9, 0.5694
rng = np.random.default_rng(5)
H = 220
k = np.arange(-H, H+1)
M = 2048
E = np.exp(2j*np.pi*np.outer(np.arange(M)/M, k))


def city(A, F, B, r, e, ph, lam):
    """periodic solution of (1) for the input ph (Fourier coefficients), as Fourier coefficients of p, v, u"""
    D = 1j*2*np.pi*k/lam
    j = k[:, None]-k[None, :]
    T = np.where(abs(j) <= H, ph[np.clip(j+H, 0, 2*H)], 0)
    one = (k == 0)*1.
    hv = r/(D+r); hu = e/(D+e)                     # v = hv (p phi), u = hu v
    # (D + A) p + F p phi - B u = A + F - B
    q = np.linalg.solve(np.diag(D+A)+(F-B*hu*hv)[:, None]*T, (A+F-B)*one)
    v = hv*(T@q)
    return q, v, hu*v


f = lambda x: (E@x).real
for eps in (1e-5, 1e-6, 1e-8):
    worst = np.zeros(6); err4 = 0; cnt = 0
    for _ in range(60):
        n = rng.integers(1, 12); z = np.zeros(2*H+1, complex)
        cc = (rng.normal(size=n)+1j*rng.normal(size=n))/np.arange(1, n+1)
        z[H+1:H+1+n] = cc; z[H-n:H] = np.conj(cc[::-1])
        g = f(z); g = np.exp(rng.uniform(.2, 1.6)*g/abs(g).max()+rng.uniform(-1, .3)); ph = np.conj(E.T@g).conj()
        ph = (np.conj(E).T@g)/M; g = f(ph); lam = rng.uniform(.99, 1.01); d = 2j*np.pi*k/lam
        c1, c2, L = g.min(), g.max(), abs(f(d*ph)).max()
        p, v, u = city(1/eps, 1/(2*m*eps**2), 1/(2*m*eps**2)-1, 1/eps, 1/eps, ph, lam)
        kap = 1-2*m*eps**2
        if kap <= 0: continue
        zt = (v+2*m*eps*p+kap*u)/(1+kap)
        err4 = max(err4, abs(f(d*zt)*(1+kap)-2*m*((1-f(p))+eps*(1-f(v)))).max())
        r1 = f(d*zt)-m*(1-f(zt)/g)
        p2, v2, u2 = city(eps**2, c+eps, eps, 1/eps, 1., v, lam)
        r2 = f(d*p2)-c*(1-f(p2)*f(zt))
        th = np.log(f(v2)/(f(p2)*f(zt)))
        dth = f(d*v2)/f(v2)-f(d*p2)/f(p2)-f(d*zt)/f(zt)
        assert min(f(p).min(), f(v).min(), f(p2).min(), f(v2).min()) > 0
        try: b = chain(arb(eps), arb(c1), arb(c2), arb(L), arb('.99'), arb('1.01'), False)
        except AssertionError: continue
        cnt += 1; t = [abs(r1).max(), abs(r2).max(), abs(th).max(), abs(dth).max()]
        worst = np.maximum(worst, [x/float(y) for x, y in zip(t, b)]+[t[0]/eps, 1])
    print('eps %.0e: residual of (4) %.1e; largest true/bound: rho1 %.3f rho2 %.3f theta %.3f theta\' %.1e; largest |rho1|/eps %.3g, %d inputs' %
          (eps, err4, *worst[:5], cnt))

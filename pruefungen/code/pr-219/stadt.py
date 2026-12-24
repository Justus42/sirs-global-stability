"""SATZ.md sections 4 and 5: inequality (1), U' <= T, pointwise on periodic curves, by a route different from the author's city.py: a curve s(t) is
PRESCRIBED as a trigonometric polynomial, everything else (j, e, filters) follows exactly mode by mode from the raw rates, no integration in time.
Amplitudes are pushed to the edge j -> 0 or s -> 0. usage: stadt.py seed cities [noS | nofilter | badF]"""
import sys, numpy as np
rng = np.random.default_rng(int(sys.argv[1])); want = int(sys.argv[2]); ctl = sys.argv[3] if len(sys.argv) > 3 else ''; h = lambda q: q-1-np.log(q); n = 1024
def draw(kind):
    while True:
        w = rng.choice([1, 2.5]); mu, nu, ka, al, ga, de, da, dy, eta = np.exp(rng.normal(0, w, 9))
        if rng.random() < .35: eta = 0.
        if rng.random() < .3: da = 0.
        if rng.random() < .3: dy = 0.
        if kind == 4:
            ga = 0.
            if rng.random() < .15: nu = 0.
            if rng.random() < .05: ka = 0.
        rh, ro, eh = al+ka+da, ga+dy, de+eta; b = eh+nu; f1 = 2*eta*nu/(b+np.sqrt(max(b*b-4*eta*nu, 0))); f2 = b-f1
        if kind == 4:
            l = (eh+rh+np.sqrt((eh-rh)**2+4*de*ka))/2; m = (eh*rh-de*ka)/l
            if f1 < m*(1-1e-6): return (mu, nu, ka, al, ga, de, da, dy, eta), f1, f2, (m, None, l)
        else:
            if not (ka*(rh-ro) > al*ga and ka*(eh-ro) > al*ga): continue
            N = lambda q: (eh-q)*(rh-q)*(ro-q)-de*(ka*(ro-q)+al*ga); L = []
            for lo, hi, sg in ((0, ro, 1), (ro, rh, -1), (max(rh, eh), 2*(eh+rh+ro), 1)):
                for _ in range(100): mid = (lo+hi)/2; lo, hi = (mid, hi) if sg*N(mid) > 0 else (lo, mid)
                L.append((lo+hi)/2)
            if f1 >= L[0]*(1-1e-6): continue
            F = (f2-L[1])*(rh-L[0])*(ro-L[0]) >= (eh-L[1])*(L[1]-L[0])*(L[2]-L[0])
            if F == (ctl != 'badF'): return (mu, nu, ka, al, ga, de, da, dy, eta), f1, f2, tuple(L)
worst = 9.; neg = curves = skipped = nan = 0; mx = 9.; cities_neg = 0
for c in range(want):
    kind = 5 if ctl == 'badF' or c % 2 else 4; (mu, nu, ka, al, ga, de, da, dy, eta), f1, f2, L = draw(kind); rh, ro, eh = al+ka+da, ga+dy, de+eta; ell = np.exp(rng.normal(0, 2.5)); seen = False
    for _ in range(12):
        om = np.exp(rng.normal(np.log(mu+L[0])/2+np.log(L[2])/2, 2.)); k = np.fft.rfftfreq(n, 1/n); amp = np.where((k > 0) & (k <= rng.integers(1, 40)), rng.normal(size=k.size)+1j*rng.normal(size=k.size), 0)/np.maximum(k, 1)**rng.uniform(.3, 2); amp[0] = rng.normal()*rng.random()
        p = 1j*k*om+mu; ap = lambda T, q: np.fft.irfft(T*q, n); G = (p+rh)*(p+ro)*((p+nu)*(p+eh)-de*nu)/((p+eh)*(p+rh)*(p+ro)-de*(ka*(p+ro)+al*ga))
        g = ap(1, amp); j1 = ell*ap(G, amp); top = max(g.max(), -j1.min(), 1e-300); lam = (1-10**rng.uniform(-6, -.3))/top; amp = amp*lam; g = g*lam; j = 1+j1*lam; s = 1-g; ds = -ap(1j*k*om, amp)
        e = 1+ap((mu+rh)/(p+rh), np.fft.rfft(j-1))
        if e.min() <= 0 or s.min() <= 0 or j.min() <= 0: skipped += 1; continue      # j < 0 between grid points, not admissible
        T = np.log(s)+j/s-j-ell*(1-1/s)*ds+h(j/e); terms = np.abs(np.log(s))+j/s+j+ell*np.abs((1-1/s)*ds)+h(j/e)
        m, l = L[0]-f1, L[2]-f1; mt = mu+f1; P = p-mu+mt; E = f2-f1; r1, r2, e1 = rh-f1, ro-f1, eh-f1                    # shifted rates, P = d/dt + mu~
        if kind == 4: c3 = de*ka; lams = [m, l]; w = [(nu-f1)*m*(r1-m)/(l-m), (nu-f1)*l*(l-r1)/(l-m)]
        else:
            l2 = L[1]-f1; c3 = (l-r1)*(l-r2); n1 = E-l2; b = lambda i, a, z: i*(r1-i)*(r2-i)/((a-i)*(z-i)); lams = [m, l2, l]; w = [n1*b(m, l2, l)-(e1-l2)*m, n1*b(l2, m, l), n1*b(l, m, l2)]
        dU = 0*s
        if ctl != 'nofilter':
            for lm, wi in zip(lams, w): Xh = -amp*(lm+mt)/(P+lm); X = 1+ap(1, Xh); dU = dU+ell*wi/(lm+mt)**2*(1-1/X)*ap(1j*k*om, Xh)
        if c3 > 0 and ctl != 'noS':
            kk = ell*c3; be = l/kk if kk <= l else (l+m-l*m/kk)/kk; q = max(1, be); d = 1+be; xh = kk*P/((P+l)*(P+m))*amp; Mh = -((l+m)*P+l*m)/((P+l)*(P+m))*amp+be*xh
            xi = 1+ap(1, xh); M = d+ap(1, Mh); mx = min(mx, xi.min(), (M/s-1).min()); chi2 = np.where(xi >= 1, 1/np.abs(xi), (1-.5*np.log(np.abs(xi)))**2)
            dU = dU+(1-chi2)/q/kk*ap(1j*k*om, xh)+kk/(l*m)*(1-d/M)*ap(1j*k*om, Mh)
        v = ((T-dU)/(1+terms+np.abs(dU))).min(); curves += 1; nan += not np.isfinite(v); neg += v < -1e-7; seen |= v < -1e-7; worst = min(worst, v)
    cities_neg += seen
print(f'{ctl or "theorem":9} cities {want}, curves {curves} of {n} points (skipped {skipped}, not a number {nan}): violated on {neg} curves in {cities_neg} cities, smallest scaled value {worst:.1e}, smallest of xi and M/s-1 {mx:.1e}')

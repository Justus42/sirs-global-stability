"""Where the bounds for k are attained on each curve q (certificate.py), and how often M changes sign. Guides a proof by hand."""
import numpy as np, collections, certificate as ce; np.seterr(all='ignore')
rng = np.random.default_rng(2); cnt = collections.Counter(); sg = collections.Counter(); 
for _ in range(60):
    s, c, rho = rng.uniform(.03, .95), 10**rng.uniform(-2, 2), rng.uniform(.05, .95)
    F, xe, pe, k, C = ce.setup(c, 1., s, rho); qe = np.log(xe)-np.log(pe)/s
    for dq in np.linspace(-6, 6, 24):
        q = qe+dq; lp = np.linspace(-40, 0, 40001); lx = q+lp/s; ok = np.exp(np.minimum(lx, 1))+np.exp(lp) <= 1; lx, lp = lx[ok], lp[ok]
        x, p = np.exp(lx), np.exp(lp); z = 1-x-p; r = p/x; M = r+1/s-c*z/(s*p); R = C*np.log((x+s*p)/rho)-(c*z-rho*r)
        sg[int((np.diff(np.sign(M)) != 0).sum())] += 1
        up = np.where(M > 0, R/M, np.inf); lo = np.where(M < 0, R/M, -np.inf); i, j = up.argmin(), lo.argmax()
        f = lambda i: 'edge z=0' if i >= len(p)-2 else ('deep' if i < 5 else 'inside')
        cnt[f(i), f(j)] += 1
print('sign changes of M along a curve', dict(sg)); print('(upper, lower) attained at', dict(cnt))

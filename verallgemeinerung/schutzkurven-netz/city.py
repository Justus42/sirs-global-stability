"""One city as an input-output map phi -> v (all relative to equilibrium), time unit 1/gamma.
   v' = s*phi - v,   s = 1 - kappa*( w + P*w ),  w = v-1,  kappa = y*/x* > 0.
Test quantity for a periodic course of period L:
   gap = [ln<phi> - <ln phi>] - [ln<v> - <ln v>]      (< 0 : output more uneven than input)
Parametrisation: v'/v = r-1 with <r>=1, so phi = v*r/s; v and s>0 are exact up to the grid."""
import numpy as np
from scipy.optimize import minimize

def Phat(kind, om):
    """Laplace transform of P (still immune after t) at i*om; kind = ('stages',[mean durations]) or ('fixed',T) or ('mix',[(p,[durations])..])"""
    k, par = kind
    lam = 1j*np.asarray(om, float)
    z = np.abs(lam) < 1e-14
    l = np.where(z, 1.0, lam)
    if k == 'stages':
        d = np.array(par, float); T = d.sum()
        q = np.ones_like(l)
        for t in d: q = q/(1+l*t)
    elif k == 'fixed':
        T = par; q = np.exp(-l*T)
    elif k == 'atoms':            # arbitrary law of the duration: masses p at times tau
        tau, p = par; T = p@tau; q = np.exp(-np.outer(l, tau))@p
    elif k == 'mix':
        T = sum(p*sum(d) for p, d in par); q = 0
        for p, d in par:
            qq = np.ones_like(l)*p
            for t in d: qq = qq/(1+l*t)
            q = q+qq
    return np.where(z, T, (1-q)/l)

def worst(kind):
    """min over om of 1 + Re Phat(i om) (gamma=1)."""
    om = np.logspace(-5, 5, 400001)
    return 1+Phat(kind, om).real.min()

def scaled(kind, target):
    """scale the durations so that 1+min Re Phat = target. Re Phat scales linearly with duration."""
    m = worst(kind)-1; f = (target-1)/m
    k, par = kind
    if k == 'stages': return (k, [f*t for t in par])
    if k == 'fixed': return (k, f*par)
    return (k, [(p, [f*t for t in d]) for p, d in par])

class City:
    def __init__(self, kind, N):
        self.kind, self.N = kind, N
        self.k = np.fft.fftfreq(N, 1/N); self.k[N//2] = 0 if N % 2 == 0 else self.k[N//2]
    def mult(self, L):
        return 1+Phat(self.kind, 2*np.pi*self.k/L)
    def integ(self, f):
        F = np.fft.fft(f); ik = 2j*np.pi*self.k; ik[self.k == 0] = 1; F = F/ik; F[self.k == 0] = 0
        return np.fft.ifft(F).real
    def state(self, b, alpha, lk, lL):
        L, ka = np.exp(lL), np.exp(lk)
        r = np.exp(b-b.max()); r /= r.mean()
        a = L*self.integ(r-1)+alpha
        v = np.exp(a)
        q = np.fft.ifft(self.mult(L)*np.fft.fft(v-1)).real
        s = 1-ka*q
        return r, a, v, q, s
    def gap(self, X, grad=True):
        N = self.N; b, alpha, lk, lL = X[:N], X[N], X[N+1], X[N+2]
        L, ka = np.exp(lL), np.exp(lk)
        r, a, v, q, s = self.state(b, alpha, lk, lL)
        if not (s.min() > 1e-9 and np.isfinite(v).all()): return (1e3, np.zeros(N+3)) if grad else 1e3
        phi = v*r/s; mp, mv = phi.mean(), v.mean()
        J = np.log(mp)-np.log(mv)-np.log(r).mean()+np.log(s).mean()
        if not grad: return J
        gs = (-phi/s/mp+1/s)/N
        M = self.mult(L)
        gq = -ka*gs
        gv = r/s/mp/N-1/mv/N+np.fft.ifft(np.conj(M)*np.fft.fft(gq)).real
        ga = gv*v
        gr = v/s/mp/N-1/r/N - L*self.integ(ga)      # integ is antisymmetric
        gb = r*(gr-(gr*r).mean())
        e = 1e-5
        dM = (self.mult(L*np.exp(e))-self.mult(L*np.exp(-e)))/(2*e)
        gL = (ga*(a-alpha)).sum()+(gq*np.fft.ifft(dM*np.fft.fft(v-1)).real).sum()
        return J, np.concatenate([gb, [ga.sum(), (gs*(s-1)).sum(), gL]])

def search(kind, N, rng, starts, maxiter=1500, Lrange=(0.3, 300), krange=(1e-3, 1e2), reg=0.0):
    C = City(kind, N); out = []; th = np.arange(N)/N
    for _ in range(starts):
        for _ in range(200):
            b = sum(rng.normal()*rng.choice([.3, 1, 2])*np.cos(2*np.pi*(j*th+rng.random())) for j in range(1, rng.integers(2, 6)))
            L = np.exp(rng.uniform(*np.log(Lrange))); b = b*min(1, 6/L)*rng.choice([.3, 1, 1])
            X = np.concatenate([b, [rng.normal()*.5, rng.uniform(*np.log(krange)), np.log(L)]])
            if C.gap(X, False) < 1e2: break
        else: continue
        amp0 = 0
        f = lambda X: C.gap(X)
        bd = [(-25, 25)]*N+[(-8, 8), tuple(np.log(krange)), tuple(np.log(Lrange))]
        # normalise by the size of the output's unevenness, otherwise the trivial course (gap 0) attracts everything
        def g(X):
            J, G = C.gap(X)
            if J >= 1e3: return J, G
            Q, GQ = uneven(C, X)
            return J/(Q+1e-6), G/(Q+1e-6)-J*GQ/(Q+1e-6)**2
        res = minimize(g, X, jac=True, method='L-BFGS-B', bounds=bd, options=dict(maxiter=maxiter, maxfun=2*maxiter, maxcor=30))
        Q, _ = uneven(C, res.x)
        out.append((res.fun, C.gap(res.x, False), Q, np.exp(res.x[N+1]), np.exp(res.x[N+2]), res.x))
    out.sort(key=lambda t: t[0]); return out

def uneven(C, X):
    """ln<v> - <ln v> and gradient"""
    N = C.N; b, alpha, lk, lL = X[:N], X[N], X[N+1], X[N+2]; L = np.exp(lL)
    r = np.exp(b-b.max()); r /= r.mean(); a0 = L*C.integ(r-1); a = a0+alpha; v = np.exp(a)
    Q = np.log(v.mean())-a.mean()
    ga = v/v.mean()/N-1/N
    gr = -L*C.integ(ga)
    return Q, np.concatenate([r*(gr-(gr*r).mean()), [ga.sum(), 0, (ga*a0).sum()]])

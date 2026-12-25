"""Own time simulation of the temporary measure (section 5 of PR 266).
Cohorts move along characteristics (dt = da). Within one step the force is frozen at its midpoint value and every age stage
is advanced with its EXACT 2x2 propagator (the author uses an implicit Runge-Kutta scheme). usage: dynamics.py case dt"""
import sys, numpy as np
from levels import EX

def propag(lam, g, w, t):
    """vectorised exact step: v -> ve + E (v - ve)"""
    det = (lam + w)*g + w*lam; se, ie = w*g/det, w*lam/det; m = -(lam + w + g)/2; D = m*m - det
    q = np.sqrt(D.astype(complex)); e = np.exp((m + q)*t); f = np.exp((m - q)*t); C = ((e + f)/2).real
    S = np.where(np.abs(q)*t > 1e-6, ((e - f)/(2*np.where(q == 0, 1, q))).real, t*np.exp(m*t))
    return se, ie, C + S*(-(lam + w) - m), -S*w, S*lam, C + S*(-g - m)

class Model:
    def __init__(s, name, dt):
        s.dt = dt
        if name == 'Table 1':
            n = int(round(80/dt)); a = (np.arange(n) + .5)*dt; e = np.arange(n + 1)*dt; G0 = lambda a: 22.7*a*np.exp(-.0934*a)
            mu = lambda a: 5.8*(2e-3 + 9e-2*np.exp(-2.1*a) + 1e-4*np.exp(.09*a)); M = np.concatenate([[0], np.cumsum(mu(a))*dt])
            s.b, s.g, s.w = G0(a)/(22.7/.0934/np.e), 6/(1 + 11*np.exp(-.05*a)), 1/(5 - 4*np.exp(-.05*a)); s.ix = np.arange(n)
            q = G0(e)**.302*np.exp(-M)*dt; q[0] /= 2; q[-1] /= 2; s.q = q
        else:
            L, b, g, w, h = [np.array(list(map(float, x))) for x in EX[name]]; n = int(round(L.sum()/dt)); mid = (np.arange(n) + .5)*dt
            s.ix = np.searchsorted(np.cumsum(L), mid); s.b, s.g, s.w = b, g, w; H = h[s.ix]
            s.q = (np.append(H, 0) + np.append(0, H))*dt/2
        s.n = n
    def step(s, S, I, J):
        se, ie, a, b, c, d = (x[s.ix] for x in propag(J*s.b, s.g, s.w, s.dt)); x, y = S[:-1] - se, I[:-1] - ie
        return np.append(1., se + a*x + b*y), np.append(0., ie + c*x + d*y)
    def cohort(s, J):
        P = [x[s.ix] for x in propag(J*s.b, s.g, s.w, s.dt)]; S = np.ones(s.n + 1); I = np.zeros(s.n + 1); x, y = 1., 0.
        for k, (se, ie, a, b, c, d) in enumerate(zip(*P)):
            u, v = x - se, y - ie; x, y = se + a*u + b*v, ie + c*u + d*v; S[k+1] = x; I[k+1] = y
        return S, I
    def levels(s, R0):
        s.K = R0*1e-9/(s.q@s.cohort(1e-9)[1]); f = lambda J: s.K*(s.q@s.cohort(J)[1])/J - 1; Js = np.geomspace(.02, 30, 45); v = [f(J) for J in Js]; out = []
        for k in range(44):
            if v[k]*v[k+1] < 0:
                a, c = Js[k], Js[k+1]
                for _ in range(22):
                    m = np.sqrt(a*c); a, c = (m, c) if f(m)*v[k] > 0 else (a, m)
                out.append(np.sqrt(a*c))
        return out
    def run(s, J0, years, cut=0., D=0., shock=1.):
        S, I = s.cohort(J0); I = np.minimum(I*shock, 1 - S); J = s.K*(s.q@I); track = []
        for m in range(int(round(years/s.dt))):
            t = m*s.dt; f = 1 - cut if t < D - 1e-9 else 1.
            _, I1 = s.step(S, I, f*J); J1 = s.K*(s.q@I1); S, I = s.step(S, I, f*(J + J1)/2); J = s.K*(s.q@I); track.append(J)
        k = int(60/s.dt); return min(track[-k:]), max(track[-k:])

CASES = {'wide malaria ranges': (2.148, [(.1, 10), (.1, 20), (.2, 5), (.2, 10), (.4, 2), (.4, 5)], 700),
         'ranges widened twofold': (1.9, [(.2, 40), (.3, 10), (.3, 20), (.5, 5), (.5, 10)], 500),
         'at most 100-fold': (2., [(.2, 60), (.4, 20), (.4, 60)], 500),
         'Table 1': (5., [(.3, 5), (.3, 20), (.7, 5), (.7, 20)], 250)}
if __name__ == '__main__':
    name, dt = sys.argv[1], float(sys.argv[2]); R0, ms, years = CASES[name]; M = Model(name, dt); L = M.levels(R0)
    print(f'{name}, R0 = {R0}, dt = {dt}: levels J =', np.round(L, 4), flush=True)
    for J in sorted({L[0], L[-1]}):
        for sh in (.95, 1.05): print('   start at %.4f, infected x %.2f: last 60 years J in [%.4f, %.4f]' % (J, sh, *M.run(J, years, shock=sh)), flush=True)
    if len(sys.argv) > 3: ms = [tuple(map(float, x.split(':'))) for x in sys.argv[3].split(',')]
    for c, D in ms: print('   -%d %% for %g years, then %g years as before: last 60 years J in [%.4f, %.4f]' % (round(100*c), D, years - D, *M.run(L[-1], years, c, D)), flush=True)

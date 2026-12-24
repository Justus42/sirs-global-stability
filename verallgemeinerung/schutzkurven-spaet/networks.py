"""Attack by simulation (floating point, a hint only): do networks keep oscillating?  Networks of 1 to 5 cities, y(0) between 1e-12 and 0.05.
Usage: networks.py kind count seed
  states   two states of protection, leak e from the strong state, loss d from the weak one, e <= d (theorem 1), ordinary differential equations
  states3  control: three states in a row without leak, gamma*T between 600 and 1500
  rule     risk of loss is a rising step function with E h(D) between 1.7 h(0) and 2 h(0) (true delays)
  steep    control: E h(D) between 6 h(0) and 20 h(0)"""
import sys, numpy as np
from numba import njit
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
from hazard_rule import rescale, mean_risk_at_loss

@njit(cache=True, fastmath=False)
def run_states(W, g, a, leak, z, y, dt, steps):
    """z[i,k] states of protection, left at rate a[i,k], share leak[i,k] goes to susceptible, rest to the next state; exponential midpoint steps"""
    n, K = z.shape; lo = np.full((3, n), np.inf); hi = np.zeros((3, n)); win = steps//10; low = np.inf
    def slope(y, z, dy, dz):
        for i in range(n):
            x = 1-y[i]-z[i].sum(); f = 0.
            for j in range(n): f += W[i, j]*y[j]
            dy[i] = x*f-g[i]*y[i]; inn = g[i]*y[i]
            for k in range(K): out = a[i, k]*z[i, k]; dz[i, k] = inn-out; inn = out*(1-leak[i, k])
    k1y, k2y, k3y, k4y = np.zeros(n), np.zeros(n), np.zeros(n), np.zeros(n); k1, k2, k3, k4 = np.zeros((n, K)), np.zeros((n, K)), np.zeros((n, K)), np.zeros((n, K))
    for s in range(1, steps+1):
        slope(y, z, k1y, k1); slope(y+dt/2*k1y, z+dt/2*k1, k2y, k2); slope(y+dt/2*k2y, z+dt/2*k2, k3y, k3); slope(y+dt*k3y, z+dt*k3, k4y, k4)
        y = y+dt/6*(k1y+2*k2y+2*k3y+k4y); z = z+dt/6*(k1+2*k2+2*k3+k4); low = min(low, y.min()); w = (steps-s)//win
        if w < 3:
            for i in range(n): lo[w, i] = min(lo[w, i], y[i]); hi[w, i] = max(hi[w, i], y[i])
    return lo, hi, low, y

@njit(cache=True)
def run_delay(W, g, hz, D, P, S, y, past, dt, steps):
    """S[i,j] = int over ages in piece j of P(a) y(t-a) da; piece j starts D[i,j] steps after recovery with P = P[i,j]; second order predictor-corrector"""
    n, J = hz.shape; M = D.max()+2; buf = np.empty((n, M))
    for i in range(n): buf[i, :] = past[i]; buf[i, 0] = y[i]
    lo = np.full((3, n), np.inf); hi = np.zeros((3, n)); win = steps//10; low = np.inf; eh = np.exp(-hz*dt); eg = np.exp(-g*dt); I0 = np.zeros((n, J)); I1 = np.zeros((n, J)); S1 = S.copy(); f0 = np.zeros(n); f1 = np.zeros(n); yp = y.copy()
    def inflow(p, I):
        for i in range(n):
            for j in range(J):
                I[i, j] = P[i, j]*buf[i, (p-D[i, j]) % M]
                if j+1 < J: I[i, j] -= P[i, j+1]*buf[i, (p-D[i, j+1]) % M]
    def force(y, S, f):
        for i in range(n):
            F = 0.
            for j in range(n): F += W[i, j]*y[j]
            f[i] = (1-y[i]-g[i]*S[i].sum())*F
    inflow(0, I0); force(y, S, f0)
    for s in range(1, steps+1):
        p = s % M; yp = y*eg+f0*(1-eg)/g
        for _ in range(2):
            buf[:, p] = yp; inflow(p, I1); S1 = eh*S+dt/2*(eh*I0+I1); force(yp, S1, f1); yp = y*eg+dt/2*(eg*f0+f1)
        y = yp; buf[:, p] = y; inflow(p, I1); S = eh*S+dt/2*(eh*I0+I1); force(y, S, f0); I0[:] = I1; low = min(low, y.min()); w = (steps-s)//win
        if w < 3:
            for i in range(n): lo[w, i] = min(lo[w, i], y[i]); hi[w, i] = max(hi[w, i], y[i])
    return lo, hi, low, y

def network(rng, n, g, control):
    W = np.exp(rng.uniform(-4, 1, (n, n)))*(rng.random((n, n)) < .6)+np.exp(rng.uniform(-5, 0))*np.roll(np.eye(n), 1, 0)+(np.eye(n) if n == 1 else 0)
    if control: W = .02*W+np.eye(n)
    R0 = rng.uniform(1.08, 1.16) if control == 'states3' else rng.uniform(1.5, 3) if control else 1+np.exp(rng.uniform(-2.5, 1.6))
    return W*R0/np.abs(np.linalg.eigvals(W/g[:, None])).max(), R0

def fixed_point(W, g, T):
    y = np.full(g.size, .5/(1+g*T).max())
    for _ in range(200000):
        f = W@y; q = f/(g+f*(1+g*T))
        if np.abs(q/y-1).max() < 1e-13: break
        y = q
    return y

if __name__ == '__main__':
    kind, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rng = np.random.default_rng(seed); dt = .04; osc = []; gT = []; far = 0.; low = np.inf; swing = 0.
    for b in range(count):
        n = rng.integers(1, 6); g = np.exp(rng.uniform(-.5, .5, n)); ctl = kind if kind in ('states3', 'steep') else ''; W, R0 = network(rng, n, g, ctl)
        y = np.minimum(10**rng.uniform(-12, -1.3)*10**rng.uniform(-1, 0, n), .05); lev = rng.uniform(0, .9, n)
        if kind.startswith('states'):
            K = 3 if ctl else 2; T = np.exp(rng.uniform(np.log(600), np.log(1500), n)) if ctl else np.exp(rng.uniform(np.log(1), np.log(400), n)); d = np.exp(rng.uniform(-1.5, 1.5, (n, K))) if not ctl else np.ones((n, K)); leak = np.zeros((n, K)); leak[:, -1] = 1
            if not ctl: leak[:, 0] = np.minimum(1, d[:, 1]/d[:, 0])*rng.choice([0, .01, .1, .5, .9, .99], n)   # e = a*share <= d
            m = (1/d[:, 0]+((1-leak[:, 0])/d[:, 1:].T).sum(0)); d *= (m/T)[:, None]; T = T/g; d *= g[:, None]
            z = lev[:, None]*rng.dirichlet(np.ones(K), n); H = max(6000, 60*(g*T).max()); lo, hi, lw, ye = run_states(W, g, d, leak, z, y, dt, int(H/dt))
        else:
            J = 5; T = np.exp(rng.uniform(np.log(30), np.log(200), n) if ctl else rng.uniform(np.log(2), np.log(200), n)); hz = np.zeros((n, J)); D = np.zeros((n, J), int)
            for i in range(n):
                while True:
                    h = 1+np.r_[0, np.cumsum(rng.exponential(size=J-1)**rng.choice([1, 3]))]; s = np.sort(rng.exponential(size=J-1))*rng.choice([.1, .3, 1]); h = rescale(h, s, rng.uniform(6, 20) if ctl else rng.uniform(1.7, 2))
                    if h is None or h[-1] > 60: continue
                    e = np.r_[0, s]; q = np.r_[1, np.exp(-np.cumsum(h[:-1]*np.diff(e)))]; m = ((q-np.r_[q[1:], 0])/h).sum(); k = np.rint(e*T[i]/m/dt).astype(int)
                    if (np.diff(k) > 0).all(): break
                hz[i] = h*m/T[i]; D[i] = k                                             # rounding of the jump times changes E h(D) slightly
                if not ctl:
                    r = rescale(hz[i], k[1:]*dt, 2.); hz[i] = r if r is not None and mean_risk_at_loss(hz[i], k[1:]*dt) > 2*hz[i, 0] else hz[i]
            P = np.exp(-np.c_[np.zeros(n), np.cumsum(hz[:, :-1]*np.diff(D, axis=1)*dt, axis=1)]); seg = (P-np.c_[P[:, 1:], np.zeros(n)])/hz; T = seg.sum(1)
            past = lev/(g*T); H = max(6000, 60*(g*T).max()); lo, hi, lw, ye = run_delay(W, g, hz, D, P, past[:, None]*seg, y, past, dt, int(H/dt))
        sw = ((hi-lo)/hi).max(1); gT.append((g*T).max()); low = min(low, lw); dev = np.abs(ye/fixed_point(W, g, T)-1).max()
        if not sw[0] < 1e-3: osc.append((b, n, R0, gT[-1], sw[::-1]))
        else: far = max(far, dev); swing = max(swing, sw[0])
    keep = [o for o in osc if not o[4][2] < .9*o[4][0]]
    print(f'{kind} seed {seed}: {count} networks, largest gamma*T {min(gT):.1f} to {max(gT):.0f}, lowest y {low:.0e}; swing > 1e-3 in the last tenth: {len(osc)}, of these not shrinking: {len(keep)}; the others: swing <= {swing:.1e}, distance from equilibrium <= {far:.1e}')
    for b, n, R0, G, s in osc[:4]: print(f'   network {b}: {n} cities, R0 {R0:.2f}, gamma*T {G:.0f}, swings', np.array2string(s, precision=4))

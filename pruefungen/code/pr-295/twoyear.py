"""Can a twin cover two FULL years?  Whole year as overlap: x0(1) = x1(0), h(1) = h(0), beta(1) = beta(0)."""
import sys, time
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares


def setup(p):
    g, d, D = np.exp(p[5:8]); s0, i0, s1, i1 = p[0], np.exp(p[1]), p[2], np.exp(p[3]); b = np.exp(p[4])*g
    DP = (1-i1)/s1-(1-i0)/s0; h = 1+(D-d)*DP/(d*DP-b*(i1-i0))
    return g, d, D, np.array([s0, p[1], s1, p[3], h]), b


def bet(u, d, D):
    i0, i1 = np.exp(u[1]), np.exp(u[3])
    return (d*u[4]-D)*((1-i1)/u[2]-(1-i0)/u[0])/((u[4]-1)*(i1-i0))


def flow(p, dense=None):
    g, d, D, u0, b0 = setup(p)
    cnt = [0]
    def f(t, u):
        cnt[0] += 1
        if cnt[0] > 6000: raise RuntimeError("stiff")          # near a singular point, give up this start
        i0, i1 = np.exp(u[1]), np.exp(u[3]); b = bet(u, d, D)
        return [-b*u[0]*i0+d*(1-u[0]-i0), b*u[0]-g, -b*u[2]*i1+d*(1-u[2]-i1), b*u[2]-g, (u[4]-1)*b*i0-(D-d)*u[4]-(d*u[4]-D)*(1-i0)/u[0]]
    ok = lambda t, u: min(bet(u, d, D)/g-.01, 100-bet(u, d, D)/g, u[4], 1-u[4]*u[0]-np.exp(u[1]), 1-u[4]*u[2]-np.exp(u[3]))
    ok.terminal = True
    r = solve_ivp(f, (0, 1), u0, method="LSODA", rtol=1e-9, atol=1e-11, events=ok, t_eval=dense)
    return r, g, d, D, u0, b0


def res(p):
    try:
        with np.errstate(all="ignore"): r, g, d, D, u0, b0 = flow(p)
        if r.t[-1] < 1 or not np.isfinite(r.y).all(): return np.full(5, 20*(2-r.t[-1]))
        u = r.y[:, -1]; b = bet(u, d, D)
        return np.array([5*(u[0]-u0[2]), u[1]-u0[3], 5*(u[4]-u0[4]), np.log(b/b0), 0])
    except Exception: return np.full(5, 60.)


rng = np.random.default_rng(int(sys.argv[1])); t0 = time.time(); tried = 0; hits = []
lo = [.03, np.log(1e-6), .03, np.log(1e-6), -2, np.log(365/30), np.log(.02), np.log(.02)]
hi = [.97, np.log(.2), .97, np.log(.2), 2.7, np.log(365/4), np.log(8), np.log(8)]
while time.time()-t0 < 75:
    p = rng.uniform(lo, hi); g, d, D, u0, b0 = setup(p)
    if abs(p[6]-p[7]) < .2 or u0[4] <= 0 or max(u0[4]*p[0]+np.exp(p[1]), u0[4]*p[2]+np.exp(p[3])) >= 1: continue
    v = res(p)
    if v[4] != 0: continue
    tried += 1
    s = least_squares(res, p, bounds=(lo, hi), diff_step=1e-6, max_nfev=25)
    q = s.x
    if abs(q[6]-q[7]) > .1 and abs(q[1]-q[3]) > .05: hits.append((np.abs(s.fun).max(), q))
hits.sort(key=lambda z: z[0])
print("seed", sys.argv[1], "starts", tried)
for e, q in hits[:4]:
    print("  closure %.1e  S %.4f->%.4f I %.2e->%.2e beta0/gamma %.2f 1/gamma %.1f d  immunity %.2f y vs %.2f y" % (e, q[0], q[2], np.exp(q[1]), np.exp(q[3]), np.exp(q[4]), 365/np.exp(q[5]), np.exp(-q[6]), np.exp(-q[7])))

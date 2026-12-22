"""Floating-point hints only: trajectories of system (2) of the paper.
Positive control: the unstable example W must be recognised as not settling."""
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from scipy.integrate import solve_ivp
from proofs import network, equil, rhs, What
def run(p, y0, T):
    n = len(p["A"])
    # logarithmic variables for I keep tiny infection levels honest
    def g(t, z):
        y = z.reshape(3, n).copy(); y[1] = np.exp(y[1]); d, _ = rhs(p, y); d[1] = d[1]/y[1]; return d.ravel()
    z0 = y0.copy(); z0[1] = np.log(z0[1])
    gone = lambda t, z: z[n:2*n].max()+200          # infection below e^-200 everywhere
    gone.terminal = True
    s = solve_ivp(g, (0, T), z0.ravel(), method="LSODA", rtol=1e-9, atol=1e-11, events=gone)
    y = s.y.reshape(3, n, -1); y[1] = np.exp(y[1]); return s.t, y
def one(job):
    seed, mode = job; rng = np.random.default_rng(seed); import proofs; proofs.rng = rng
    while True:
        n = int(rng.integers(1, 5)); p = network(n, 0); p["d"] = np.exp(rng.uniform(-2, 1, n)); p["x"] *= rng.random(n) < .7
        if mode == "theorem3": p["x"] = np.maximum(p["x"], .05)
        N0 = p["A"]/p["d"]; r = p["g"]+p["d"]
        R0 = max(abs(np.linalg.eigvals(What(p, N0)/r))); goal = rng.uniform(1.1, 6) if mode != "below" else rng.uniform(.3, .97)
        p["t"] = p["t"]*goal/R0
        if mode == "theorem3": p["a"] = p["d"]*rng.uniform(0, .02, n)*(rng.random(n) < .7)
        break
    N = N0*np.exp(rng.normal(0, 1.2, n)); y0 = np.array([N, N*10.**rng.uniform(-9, 0, n), N*rng.random(n)])
    t, y = run(p, y0, 400/min(p["d"].min(), 1))
    if mode == "below": return y[1, :, -1].max() < 1e-8 and y[1, :, -1].max() < 1e-4*y[1, :, 0].max()
    i, Ns = equil(p); return np.abs(y[1, :, -1]/(i*Ns)-1).max() < 1e-4
if __name__ == "__main__":
    with ProcessPoolExecutor(4) as ex:
        for mode in ("theorem1", "below", "theorem3"):
            r = list(ex.map(one, [(k, mode) for k in range(80)])); print(mode, sum(r), "of", len(r), "end where claimed")
    p = {k: np.array(v, float) for k, v in dict(A=[1,80], d=[1,10], g=[5,5], x=[4,4], a=[20,500], b=[400,400], t=[13/40,1], D=[0,0]).items()}
    for y0 in ([[1,8],[1e-6,1e-6],[0,0]], [[.27,3.6],[.0334,.078],[.0333,.0278]]):
        t, y = run(p, np.array(y0, float), 60); m = t > 40; I1 = y[1,0]
        up = [k for k in range(1, len(t)) if m[k] and I1[k-1] < 1/30 <= I1[k]]; T = np.diff([t[k] for k in up])
        print(f"W: I1 in [{I1[m].min():.4f}, {I1[m].max():.4f}], period {T.mean():.3f} (control: does not settle: {np.ptp(I1[m]) > .05})")
    p = {k: np.array(v, float) for k, v in dict(A=[1,7], d=[1,1], g=[1,1], x=[3,3], a=[0,50], b=[40,40], t=[.1,1], D=[0,0]).items()}
    for y0 in ([[.6,.8],[.3,.1],[.1,0]], [[1,7],[1e-3,1e-3],[0,0]]):
        t, y = run(p, np.array(y0, float), 200); print("B from", y0, "-> I =", y[1,:,-1])

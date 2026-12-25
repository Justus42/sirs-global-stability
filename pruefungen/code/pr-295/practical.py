"""Own version of the noise experiment (weekly model, 10 years, true mean immunity 1 year): Gauss-Newton from several starts, own seeds."""
import sys
import numpy as np
from scipy.optimize import least_squares
from scipy.signal import lfilter
W = 52


def sim(rng, stages, endemic, sd=.05, rho=.96, R0=2., a=.1):
    n = (10+30*endemic)*W; z = rng.normal(size=n)*np.sqrt(1-rho**2); z[0] = rng.normal()
    e = lfilter([1], [1, -rho], z); lb = np.log(R0*(1+a*np.cos(2*np.pi*np.arange(n)/W)))+sd*e
    p = -np.expm1(-stages/W); R = np.full(stages, .4/stages*endemic); x = [.01 if endemic else 1e-3]
    for k in range(n):
        R[0] += x[-1]; x.append(np.exp(lb[k])*x[-1]*(1-R.sum())); o = p*R; R -= o; R[1:] += o[:-1]
    return np.array(x[-10*W-1:])


def fit(x, free):
    n = len(x)-1; best = (np.inf, None)
    def res(p):
        d, r0, c = np.exp(p[0]), p[1], np.exp(p[2]) if free else 1.
        S = 1-lfilter([1], [1, -np.exp(-d/W)], c*x[:-1])-r0*np.exp(-d*np.arange(n)/W)
        bad = np.minimum(S-1e-3, 0); S = np.maximum(S, 1e-3)
        y = (np.log(x[1:]/x[:-1]/S)).reshape(-1, W)
        return np.r_[(y-y.mean(0)).ravel(), 100*bad]
    for T in (.3, 1, 3, 10):
        for r in (.02, .3):
            for c in ((-.9, -.1) if free else (0,)):
                q = [-np.log(T), r]+([c] if free else [])
                try: s = least_squares(res, q, bounds=([-7, 0, -4][:len(q)], [4, 1, 1.6][:len(q)]), x_scale=[1, .1, .3][:len(q)], max_nfev=120)
                except ValueError: continue
                if s.cost < best[0]: best = (s.cost, s.x)
    return np.exp(-best[1][0])


if __name__ == "__main__":
    st, en, seed = int(sys.argv[1]), int(sys.argv[2]), 4242; rng = np.random.default_rng(seed); E = []
    for _ in range(60):
        x = sim(rng, st, en); E.append([fit(x, False), fit(x, True)])
    E = np.array(E); q = np.percentile(E, [5, 50, 95], axis=0)
    print("%-13s %-12s reporting known %.2f (%.2f-%.2f), estimate below the true 1 y in %d%% of runs; unknown %.2f (%.2f-%.2f)" % ("exponential" if st == 1 else "Erlang-3", "endemic" if en else "introduction", q[1, 0], q[0, 0], q[2, 0], 100*(E[:, 0] < 1).mean(), q[1, 1], q[0, 1], q[2, 1]))

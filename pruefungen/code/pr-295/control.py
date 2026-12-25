"""Positive control: feed the author's 1.1-year twin data to the search of waves.py; it must find BOTH rates.
Then: rank condition of theorem 4, unknown reporting factor and unknown I(0) for multi-year waves."""
import sys
import warnings
import numpy as np
warnings.simplefilter("ignore", RuntimeWarning)
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import minimize_scalar
import waves as W

z = np.load(sys.argv[1]); t = z["t"]; M = 1000
Ds = np.r_[0, np.linspace(.2, 4, 191)]
li = CubicSpline(t, np.log(z["I"]))
# own check of the data themselves: I' = lambda - g I, S' = -lambda + d (1-S-I) for (S1, 1) and (S2, 2)
g = 365/7
for S, B, d in ((z["S1"], z["B1"], 1.), (z["S2"], z["B2"], 2.)):
    cs, cb = CubicSpline(t, S), CubicSpline(t, B)
    r = solve_ivp(lambda x, u: [-cb(x)*u[0]*np.exp(u[1]) + d*(1-u[0]-np.exp(u[1])), cb(x)*u[0]-g], (0, 1.1), [S[0], np.log(z["I"][0])],
                  method="DOP853", rtol=1e-11, atol=1e-13, t_eval=t, max_step=.002)
    print("rate %.0f: own integration reproduces S, I to %.1e, %.1e (relative); beta(t+1)/beta(t)-1 at most %.1e; S+I max %.3f" % (d, np.abs(r.y[0]/S-1).max(), np.abs(np.exp(r.y[1])/z["I"]-1).max(), np.abs(B[1000:]/B[:101]-1).max(), (S+z["I"]).max()))
r = solve_ivp(lambda x, u: g*np.exp(li(x)) - Ds*u, (0, 1.1), 0*Ds, method="DOP853", rtol=1e-11, atol=1e-13, t_eval=t, max_step=.002)
W.M = 1000
v = np.array([W.misfit(t, z["S1"], z["I"], r.y[j], Ds[j])[0] for j in range(len(Ds))])
loc = [j for j in range(1, len(v)-1) if v[j] < v[j-1] and v[j] < v[j+1]]
print("positive control, local minima of the misfit over 0..4:", [(float(round(Ds[j], 3)), "%.1e" % v[j]) for j in loc])
W.M = 200
# multi-year waves with extra freedom
W.rng = np.random.default_rng(5)
found = W.scan(700)[:60]
best = []
res0 = []
for q in found:
    f = q["d"]*np.r_[0.05, .1, .2, .4, .6, .8, .9, 1, 1.1, 1.25, 1.6, 2.5, 5, 10]
    t, S, I, U = W.orbit(q, q["p"]+1, f); g = q["g"]
    amp = np.sqrt(np.mean(np.log(S[200:]/S[:-200])**2))
    k = [W.misfit(t, S, I, U[j], f[j], True) for j in range(len(f))]
    best.append([x[0]/amp for x in k])
    row = []
    for j, D in enumerate(f):
        def val(c):                                    # c = relative error of I(0)
            e = c*I[0]*np.exp(-g*t); I2 = I+e
            if I2.min() <= 0: return np.inf
            U2 = U[j] + g*c*I[0]*(np.exp(-g*t)-np.exp(-D*t))/(D-g)
            w = np.exp(-D*t); x = I2/I
            A = w*x*S**0; Z = (1-I2-U2)*x
            a = A[200:]*S[:-200]-A[:-200]*S[200:]; b = Z[200:]*S[:-200]-Z[:-200]*S[200:]
            r = a@b/(a@a); S2 = 1-I2-U2-r*w
            if S2.min() <= 0: return np.inf
            h = np.log(S2*x/S); return np.sqrt(np.mean((h[200:]-h[:-200])**2))
        cs = np.r_[-np.geomspace(.999, .01, 25), 0, np.geomspace(.01, 100, 60)]
        vv = np.array([val(c) for c in cs]); i = int(np.argmin(vv))
        m = minimize_scalar(val, bounds=(cs[max(i-1, 0)], cs[min(i+1, len(cs)-1)]), method="bounded", options={"xatol": 1e-12})
        row.append(min(vv[i], m.fun)/amp)
    res0.append(row)
f = np.array([0.05, .1, .2, .4, .6, .8, .9, 1, 1.1, 1.25, 1.6, 2.5, 5, 10])
print(len(found), "multi-year waves; smallest relative misfit over the waves")
print("  delta2/delta :", *("%8.3g" % x for x in f))
print("  I(0) unknown :", *("%8.1e" % x for x in np.min(res0, 0)))
print("  reporting unk:", *("%8.1e" % x for x in np.min(best, 0)))
# theorem 4: four rows (S, S I, I, 1), scaled columns, after an introduction
q = dict(R0=2., g=365/7, d=1., c=np.array([.1, 0]), s=.999, l=np.log(1e-3))
t, S, I, U = W.orbit(q, 6, [1.])
sm = []
for j in range(200):
    A = np.c_[S[j::200][:4], (S*I)[j::200][:4]/I.mean(), I[j::200][:4]/I.mean(), np.ones(4)]
    s = np.linalg.svd(A, compute_uv=False); sm.append(s[-1]/s[0])
print("theorem 4, after introduction, 4 years: smallest/largest singular value, best phase %.1e, median %.1e" % (max(sm), np.median(sm)))

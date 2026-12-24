"""Do the unstable examples settle into lasting waves? Simulation (floating point), a hint and no proof. Unknowns: ln y, z."""
import os; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import sys, io, contextlib, numpy as np
from scipy.integrate import solve_ivp
from counterexamples import example, ring, I, Q
def run(name, P, W, d, y0, z0, T):
    n = len(y0)
    def f(t, u):
        y = np.exp(u[:n]); z = u[n:]; x = 1-y-z
        return np.r_[x*(W@y)/y-1+(P@y)/y, y-d*z+P@z]
    s = solve_ivp(f, (0, T), np.r_[np.log(y0), z0], method='LSODA' if 'control' not in name else 'BDF', rtol=1e-9 if 'control' not in name else 1e-7, atol=1e-11, max_step=20 if 'control' not in name else np.inf)
    out = []
    for a, b in ((.6, .8), (.8, 1)):                           # two late windows: has the wave stopped changing?
        k = (s.t >= a*T) & (s.t < b*T); Y = np.exp(s.y[:n, k]); out.append((Y.max(1), Y.min(1)))
    i = int(out[1][0].argmax()); Y = s.y[i]; late = s.t > .6*T
    pk = [t for t, a, b, c in zip(s.t[1:-1], Y[:-2], Y[1:-1], Y[2:]) if b > a and b >= c and t > .6*T and b > Y[late].max()-.7]
    per = np.diff(pk).mean() if len(pk) > 1 and out[1][0][i] > 1.01*out[1][1][i] else float('nan')
    print(f"{name}: t={s.t[-1]:.0f}, max y {np.array2string(out[0][0], precision=6)} then {np.array2string(out[1][0], precision=6)}, min y {np.array2string(out[1][1], precision=3)}, period {per:.0f}", flush=True)
def go(name, P, d, y, share, T):
    with contextlib.redirect_stdout(io.StringIO()): W = example(name, P, d, y, share)
    P, W, y = (np.array(v, float) for v in (P, W, y)); d = float(d); n = len(y); z = np.linalg.solve(d*np.eye(n)-P, y)
    print(f"{name}: R0 = {np.abs(np.linalg.eigvals(np.linalg.solve(np.eye(n)-P, W))).max():.3f}, equilibrium y = {y}")
    run('   1% off equilibrium', P, W, d, y*1.01, z, T)
    run('   outbreak start    ', P, W, d, np.full(n, 1e-4), np.zeros(n), T)
    run('   control, no movement except 1e-9', 1e-9*P, W, d, np.full(n, 1e-4), np.zeros(n), 10000)
    run('   control, movement 20 times faster', 20*P, W, d, np.full(n, 1e-4), np.zeros(n), 10000)
M = Q(1, 400); sel = sys.argv[1]
if sel == 'E1b': go('E1b', [[-M, M], [M, -M]], Q(1, 500), [Q(46, 10**6), Q(790, 10**6)], [[Q(99, 100), Q(1, 100)]]*2, 30000)
if sel == 'E2': go('E2', ring([Q(1, 48), Q(1), Q(1, 156)]), Q(1, 500), [Q(47, 10**7), Q(82, 10**5), Q(22, 10**5)], I(3), 40000)
if sel == 'E4': go('E4', ring([Q(1, 31), Q(5), Q(1, 112)]), Q(1, 500), [Q(86, 10**6), Q(37, 10**4), Q(81, 10**5)], I(3), 40000)

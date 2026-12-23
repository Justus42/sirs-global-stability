"""Newton for Phi_tau(X) = shift(X) on all 1800 unknowns plus tau (Radau IIA). Residual in REAL precision, Jacobian
in double. usage: shoot.py start.txt tau0 binary_res binary_jac tableau steps iterations outprefix"""
import sys, subprocess, numpy as np, time
from mpmath import mp, mpf, nstr
mp.dps = 45
start, tau, bres, bjac, tab, steps, its, out = sys.argv[1:9]; its = int(its); D = 1800
X = [mpf(s) for s in open(start).read().split()]; tau = mpf(tau); lu = None
def run(b, jac):
    open(out + ".x", "w").write("\n".join(nstr(x, 38) for x in X))
    r = subprocess.run([b, "/tmp/w/par.txt", tab, out + ".x", nstr(tau, 38), steps, out, str(int(jac)), "4"], capture_output=True, text=True)
    if r.returncode: sys.exit(r.stdout + r.stderr)
    return [mpf(s) for s in open(out + ".phi").read().split()], np.loadtxt(out + ".f")
for q in range(its + 1):
    t0 = time.time()
    if q < 2 and q < its:                      # Jacobian from the cheap binary, then kept
        phi, f = run(bjac, True); J = np.fromfile(out + ".jac").reshape(D, D)
        G = np.zeros((D + 1, D + 1)); G[:D, :D] = J
        G[np.arange(D), np.arange(-6, D - 6) % D] -= 1
        f0 = (np.array([float(x) for x in phi]) - np.array([float(x) for x in X]))
        G[:D, -1] = f; ph = np.array([float(x) for x in X]); d = np.roll(ph, 6) - np.roll(ph, -6); G[-1, :D] = d / np.linalg.norm(d)
        inv = np.linalg.inv(G)
    phi, f = run(bres, False)
    R = [phi[i] - X[(i - 6) % D] for i in range(D)]; m = max(abs(x) for x in R)
    print(f"it {q} max residual {nstr(m, 4)}  period {nstr(300 * tau, 30)}  {time.time()-t0:.0f}s", flush=True)
    if q == its: break
    sc = m if m > 0 else mpf(1)
    dl = inv @ np.append([-float(x / sc) for x in R], 0.0)
    X = [x + sc * mpf(float(a)) for x, a in zip(X, dl[:D])]; tau += sc * mpf(float(dl[-1]))
open(out + ".tau", "w").write(nstr(tau, 38)); print("norm inverse (row sums)", f"{np.abs(inv).sum(1).max():.4g}")

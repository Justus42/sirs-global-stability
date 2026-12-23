"""Control with condition (Z): scale rates of M, start on the old wave (same absolute numbers), adaptive steps.
usage: zcontrol.py q160.x simulator "name:muS factor:muI,muR factor:t_end" ..."""
import sys, subprocess, numpy as np
from mpmath import mpf, sqrt
import model
x = np.loadtxt(sys.argv[1]).reshape(-1, 6); _, e0 = model.equilibrium()
for a in sys.argv[3:]:
    name, fs, fi, t = a.split(":"); M = dict(model.M); M["muS"] *= mpf(fs); M["muI"] *= mpf(fi); M["muR"] *= mpf(fi)
    r, e, L = model.derived(M); q1 = 2 * L / ((r + e) + sqrt((r + e) ** 2 - 4 * L)); R, eq = model.equilibrium(M, model.C)
    model.write_params(f"/tmp/w/z_{name}.par", M)
    f = np.array([[float(e0[c][q] / eq[c][q]) for q in "xyz"] for c in "MC"]).ravel(); np.savetxt(f"/tmp/w/z_{name}.txt", x * f, fmt="%.17g")
    print(f"== {name}: muS x {fs}, muI and muR x {fi} (city M): muS/(2 q1) = {float(M['muS']/(2*q1)):.6g}, (Z) {'holds' if M['muS'] <= 2*q1 else 'violated'}, R0 = {float(sqrt(R)):.5g}", flush=True)
    o = subprocess.run([sys.argv[2], f"/tmp/w/z_{name}.par", f"/tmp/w/z_{name}.txt", t, "0", "1e-6", str(float(t) / 20), f"/tmp/w/z_{name}.fin"], capture_output=True, text=True, timeout=1500).stdout
    print(o, flush=True)

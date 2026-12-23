"""Simulated control: muI, muR of M times f, raised in stages; each stage starts from the end of the previous one (same absolute numbers), 15 time units.
usage: ramp.py start.txt simulator f1 f2 ..."""
import sys, subprocess, numpy as np
import model
x = np.loadtxt(sys.argv[1]).reshape(-1, 6); _, e0 = model.equilibrium()
for f in sys.argv[3:]:
    M = dict(model.M); M["muI"] *= model.mpf(f); M["muR"] *= model.mpf(f); _, e = model.equilibrium(M, model.C)
    model.write_params("/tmp/w/ramp.par", M); q = np.array([float(e0[c][k] / e[c][k]) for c in "MC" for k in "xyz"])
    np.savetxt("/tmp/w/ramp.txt", x * q, fmt="%.17g")
    o = subprocess.run([sys.argv[2], "/tmp/w/ramp.par", "/tmp/w/ramp.txt", "15", "10000", "0", "3", "/tmp/w/ramp.fin"], capture_output=True, text=True).stdout.split("\n")
    print("f =", f, "| t, vC_min, vC_max:", *("  %s %s %s" % tuple(np.array(l.split())[[0, 3, 4]]) for l in o if l and l[0] != "#"), flush=True)
    x = np.loadtxt("/tmp/w/ramp.fin").reshape(-1, 6); e0 = e
    if x[:, 4].max() < 1.05: break

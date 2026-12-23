"""Healthy population (x = 1, z = 1e-40) with few infected. usage: outbreak.py out.txt y0 cities(all|one|C1..)  : y0 = share of the city, city C of pair 0 or all C and M"""
import sys, numpy as np, model
out, y0, w = sys.argv[1], float(sys.argv[2]), sys.argv[3]; _, e = model.equilibrium()
q = np.array([float(e[c][s]) for c in "MC" for s in "xyz"]); x = np.zeros((300, 6)); x[:, 0] = x[:, 3] = 1; x[:, [2, 5]] = 1e-40
if w == "all": x[:, 1] = x[:, 4] = y0
else: x[:, [1, 4]] = 1e-40; x[0, 4] = y0
np.savetxt(out, x / q, fmt="%.17g")

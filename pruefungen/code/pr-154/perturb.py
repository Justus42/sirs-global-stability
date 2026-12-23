"""usage: perturb.py base.txt out.txt sigma seed   (all 1800 values times exp(sigma N(0,1)))"""
import sys, numpy as np
b, o, s, q = sys.argv[1:5]; x = np.loadtxt(b).reshape(-1, 6)
np.savetxt(o, x * np.exp(float(s) * np.random.default_rng(int(q)).standard_normal(x.shape)), fmt="%.17g")

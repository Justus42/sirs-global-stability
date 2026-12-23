"""Disturb the start values of a file for fullsim: every x, y, z of every city times exp(eps * normal). usage: perturb.py in out eps seed"""
import sys
import numpy as np
L = open(sys.argv[1]).read().split('\n')
K = int(L[0].split()[0])
X = np.loadtxt(L[1+K:])
X *= np.exp(float(sys.argv[3])*np.random.default_rng(int(sys.argv[4])).normal(size=X.shape))
with open(sys.argv[2], 'w') as o:
    o.write('\n'.join(L[:1+K])+'\n')
    np.savetxt(o, X, fmt='%.17g')

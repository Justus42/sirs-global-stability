"""Review of PR 4: how reliably does the PR's own final adversary search find the
violation in the misreported case n = 3, "slow", k = 299?
Usage: python pr004_adversary_seeds.py PATH_TO_numerik"""
import sys

import numpy as np

sys.path.insert(1, sys.argv[1])
from model import sample_parameters  # noqa: E402  (code under review)
from weights import System, adversary, find_weights, unit  # noqa: E402  (code under review)

rng = np.random.default_rng([4, 3, 2, 299])
S = System(*sample_parameters(rng, 3, "slow"))
f = find_weights(S, rng)
w = np.array(f["w"]) / S.scale
y = np.array([[0.06217581904497929, 0.017025134130510836, 2.9349927297483637e-08]])
z = np.array([[0.8756264675547908, 0.6471907687973656, 0.9999999706361847]])
print("normalised V' at the missed state:", (unit(S.phi(y, z)) @ w)[0])
hits = sum(adversary(S, w, np.random.default_rng(s), m=80000, top=200, rounds=60)[1].max() > 0
           for s in range(20))
print("violation found with", hits, "of 20 seeds")

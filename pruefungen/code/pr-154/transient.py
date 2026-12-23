"""How much can a small disturbance grow before it decays? Norms of A^k (row sums = largest relative-to-equilibrium change, without p of M). usage: transient.py jac"""
import sys, numpy as np
D = 1800; J = np.fromfile(sys.argv[1]).reshape(D, D); A = J[(np.arange(D) + 6) % D]; keep = np.arange(D) % 6 != 0
Q = {1: A}
for a, b in ((1, 1), (2, 2), (4, 1), (5, 5), (10, 10), (20, 5), (25, 25), (50, 50), (100, 50), (150, 150), (300, 300), (600, 300)): Q[a + b] = Q[a] @ Q[b]
print("k steps (300 = one turn): row-sum norm and 2-norm of A^k on all values but p of M")
for k in (2, 10, 20, 50, 100, 150, 300, 600, 900): print(k, f"{np.abs(Q[k][np.ix_(keep, keep)]).sum(1).max():.4g}  {np.linalg.norm(Q[k][np.ix_(keep, keep)], 2):.4g}", flush=True)

"""Own linear programme for theorem 5: range of the mean immune time inside the window over all non-increasing curves
that reproduce the weekly incidence exactly with an annual beta."""
import sys
import numpy as np
from scipy.optimize import linprog
W, Y = 52, int(sys.argv[1]); n = W*Y
G = np.exp(-np.arange(n)/W); x = [1e-3]; S = []
for k in range(n):
    S.append(1-np.dot(G[:k+1], x[::-1])); x.append(2*(1+.1*np.cos(2*np.pi*k/W))*x[k]*S[k])
x = np.array(x); S = np.array(S)
# unknowns: drops q_a = G(a-1)-G(a) >= 0, a = 1..n-1, and h_1..h_52;  1 - sum_a G(a) x(k-a) = h S(k)
C = np.zeros((n, n-1)); cum = np.r_[0, np.cumsum(x[:n])]
for k in range(n):
    for a in range(1, k+1): C[k, a-1] = -(cum[k-a+1])          # effect of drop at age a on all ages >= a
A = np.c_[C, np.zeros((n, W))]; A[np.arange(n), n-1+np.arange(n) % W] = S
b = 1-cum[1:n+1]
Aub = np.r_[np.ones(n-1), np.zeros(W)][None]
c = np.r_[-(n-np.arange(1, n))/W, np.zeros(W)]                 # mean = n/W - sum q_a (n-a)/W
out = []
for s in (1, -1):
    r = linprog(s*c, A_ub=Aub, b_ub=[1], A_eq=A, b_eq=b, bounds=[(0, None)]*(n-1)+[(1/3, 3)]*W, method="highs")
    out.append(n/W+c@r.x if r.status == 0 else np.nan)
print(f"{Y} years: true mean in window {G.sum()/W:.3f}, possible {out[0]:.3f} .. {out[1]:.3f}; tail beyond the window is free, so the full mean has no upper bound (G({Y}) = {G[-1]:.4f})")

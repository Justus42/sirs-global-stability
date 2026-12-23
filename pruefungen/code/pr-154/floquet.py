"""All 1800 Floquet multipliers of the full ring. A = shift^-1 DPhi_{T/300}(X); multipliers are lambda^300.
usage: floquet.py label:jacfile ...  (the first one is the reference)"""
import sys, numpy as np, scipy.linalg as sl
D = 1800
def load(f):
    J = np.fromfile(f).reshape(D, D); return J[(np.arange(D) + 6) % D]   # row j of A = row of pair j+1 of DPhi
ref = None
for a in sys.argv[1:]:
    lab, f = a.split(":"); A = load(f); l, U, V = sl.eig(A, left=True, right=True); m = l ** 300; o = np.argsort(-abs(m)); l, m, V = l[o], m[o], V[:, o]; U = U[:, o]
    print(f"== {lab}: |A|_2 {np.linalg.norm(A, 2):.4g}; multipliers with modulus > 0.05: {(abs(m) > .05).sum()}, > 1e-6: {(abs(m) > 1e-6).sum()}")
    for i in range(5):
        c = 1 / abs(U[:, i].conj() @ V[:, i])      # condition number of a simple eigenvalue
        print(f"  {m[i].real:+.10f} {m[i].imag:+.10f}i  modulus {abs(m[i]):.10f}   lambda {l[i]:.8f}  cond {c:.3g}")
    if ref is None: ref = (A, m)
    else: print(f"  |A - reference|_2 = {np.linalg.norm(A - ref[0], 2):.2e}, largest change of the 14 moduli {np.abs(abs(m[:14]) - abs(ref[1][:14])).max():.1e}")

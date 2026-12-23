"""How safe is the count of multipliers outside |mu| = rho?  Smallest singular value of z - A on |z| = rho^(1/300).
A perturbation E of A with |E|_2 below the minimum cannot move an eigenvalue across the circle.
Arcs are halved until sigma(midpoint) > 1.25 * half arc length (sigma_min is 1-Lipschitz in z), so the
lower bound sigma - half arc length covers the whole circle, up to rounding and the iteration tolerance. usage: resolvent.py jacfile rho [workers]"""
import sys, os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, scipy.linalg as sl
from multiprocessing import Pool
D = 1800; J = np.fromfile(sys.argv[1]).reshape(D, D); A = J[(np.arange(D) + 6) % D]
rho = float(sys.argv[2]); R = rho ** (1 / 300)
def init():
    global b; b = np.random.default_rng(0).standard_normal(D) + 0j
def smin(z):
    M = z * np.eye(D) - T; x = b / np.linalg.norm(b); s = 0
    for _ in range(30):
        y = sl.solve_triangular(M, x, check_finite=False); x = sl.solve_triangular(M, y, trans="C", check_finite=False)
        n = np.linalg.norm(x); x /= n; o, s = s, n ** -.5
        if abs(o - s) < 1e-2 * s: break
    return s
def arc(a):
    """returns lower bound and number of evaluations on angles [a0,a1]"""
    st, lo, cnt, best = [a], 1e9, 0, (1e9, 0)
    while st:
        u, v = st.pop(); m = (u + v) / 2; s = smin(R * np.exp(1j * m)); cnt += 1; h = R * (v - u) / 2
        if s < best[0]: best = (s, m)
        if s > 1.25 * h: lo = min(lo, s - h)
        elif cnt > 40000: return 0.0, cnt, best
        else: st += [(u, m), (m, v)]
    return lo, cnt, best
if __name__ == "__main__":
    T, Q = sl.schur(A, output="complex"); print("Schur backward error", np.linalg.norm(Q @ T @ Q.conj().T - A, 2))
    d = abs(np.diag(T)); print("eigenvalues outside the circle:", (d > R).sum(), " gap to circle", (d[d < R]).max() - R, d.max() - R)
    e = np.concatenate([[0], np.geomspace(1e-4, np.pi, 256)])                  # A is real: upper half circle is enough
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 4, init) as p:
        r = []
        for q, x in enumerate(p.imap(arc, list(zip(e[:-1], e[1:])), chunksize=1)):
            r.append(x)
            if q % 16 == 15: print(f"  angles up to {e[q + 1]:.5f}: lower bound {min(y[0] for y in r):.3e}, evaluations {sum(y[1] for y in r)}", flush=True)
    print(f"rho {rho}: lower bound for sigma_min on the circle {min(x[0] for x in r):.3e}; smallest sampled {min(x[2] for x in r)}; evaluations {sum(x[1] for x in r)}")

"""Task 2, method 1: the wave as a fixed point of (flow over tau) followed by (rotate the ring by one pair).

If pair j repeats pair 0 delayed by j*tau, then flow_tau(X)_j = X_{j-1}. Unknowns: all 2400 values and tau.
Residuals in __float128 (Taylor series), Newton matrix in double. Also gives the Floquet multipliers.
Usage: shoot.py start|perturbed        (perturbed: start values changed by 5 percent, independent of the given digits)
"""
import subprocess
import sys

import mpmath as mp
import numpy as np

from common import BUILD, field, read_state, setup, start_state, write_state

mp.mp.dps = 40
mode = sys.argv[1]
P, params = setup()
n, sc = P[0], P[-1]
N = 6 * n
X = start_state(sc)
if mode == "perturbed":
    rng = np.random.default_rng(1)
    k = rng.integers(1, 6, size=(6, 4))
    a = 0.05 * rng.uniform(-1, 1, size=(6, 4))
    X = [x * mp.mpf(1 + sum(a[i % 6, q] * np.sin(2 * np.pi * k[i % 6, q] * (i // 6) / n + q) for q in range(4)))
         for i, x in enumerate(X)]
tau = mp.mpf(1) / n


def flow(X, tau, kind, steps, order, tag):
    a, b = f"{BUILD}/{mode}_in.txt", f"{BUILD}/{mode}_{tag}.txt"
    write_state(a, X)
    subprocess.run([f"{BUILD}/flow", kind, params, a, mp.nstr(tau, 38), str(steps), str(order), b], check=True)
    return read_state(b)


def jacobian(X, tau, window=50):
    a, b = f"{BUILD}/{mode}_in.txt", f"{BUILD}/{mode}_jac.bin"
    write_state(a, X)
    subprocess.run([f"{BUILD}/flow", "jac", params, a, mp.nstr(tau, 20), "500", "16", b, str(window)], check=True)
    return np.fromfile(b).reshape(N, N)


def norm(v):
    return max(abs(x) for x in v)


phase = 6 * (n // 2) + 4  # y_C of the middle pair stays fixed (it lies on the slowly falling side)
quad = False
for it in range(25):
    if it < 9 and not quad:
        J = jacobian(X, tau)
    Y = flow(X, tau, "quad" if quad else "double", 250 if quad else 500, 30 if quad else 16, "out")
    G = [Y[i] - X[(i - 6) % N] for i in range(N)]
    A = np.zeros((N + 1, N + 1))
    A[:N, :N] = J - np.roll(np.eye(N), 6, axis=0)
    A[:N, N] = [float(v) for v in field(Y, *P)]
    A[N, phase] = 1
    g = norm(G)
    d = np.linalg.solve(A, np.append([float(v / g) for v in G], 0.0))
    step = [mp.mpf(v) * g for v in d]
    # damping only matters far away from the solution
    lam = min(mp.mpf(1), mp.mpf("0.3") / max(norm(s / x for s, x in zip(step, X)), mp.mpf("1e-300")))
    X = [x - lam * s for x, s in zip(X, step)]
    tau -= lam * step[N]
    print(f"{it:2d} {'quad  ' if quad else 'double'} residual {mp.nstr(g, 4):>10}  step {mp.nstr(norm(step), 4):>10}"
          f"  damping {mp.nstr(lam, 3)}  period {mp.nstr(n * tau, 28)}", flush=True)
    if not quad and g < 1e-11:
        quad = True
    elif quad and norm(step) < 1e-27:
        break

write_state(f"{BUILD}/wave_{mode}.txt", X)
with open(f"{BUILD}/wave_{mode}_tau.txt", "w") as f:
    f.write(mp.nstr(tau, 38) + "\n")
ref = flow(X, tau, "quad", 400, 34, "fine")
print("residual with finer steps and higher order:", mp.nstr(norm(ref[i] - X[(i - 6) % N] for i in range(N)), 4))
print("1-norm bound of the inverse Newton matrix (max row sum):", f"{np.abs(np.linalg.inv(A)).sum(1).max():.3e}")
for c, name in enumerate(("x_M", "y_M", "z_M", "x_C", "y_C", "z_C")):
    v = X[c::6]
    print(f"{name}/equilibrium: min {mp.nstr(min(v), 20)}  max {mp.nstr(max(v), 20)}")
if mode == "start":
    s = start_state(sc)
    print("largest difference to the given start values (relative to equilibrium):",
          mp.nstr(norm(a - b for a, b in zip(X, s)), 4))
    J = jacobian(X, tau)
    np.save(f"{BUILD}/monodromy.npy", J)
    ev = np.linalg.eigvals(np.roll(J, -6, axis=0))  # rotate back, so the wave is a fixed point
    ev = ev[np.argsort(-abs(ev))]
    print("Floquet multipliers over one period, sorted by size:")
    for v in ev[:12]:
        w = v**n
        print(f"   |mu| = {abs(w):.10f}   mu = {w.real:+.8f} {w.imag:+.8f}i   rate per period {n * np.log(abs(v)):+.6f}")
    print("multipliers with |mu| > 1 + 1e-6:", int((abs(ev) ** n > 1 + 1e-6).sum()))

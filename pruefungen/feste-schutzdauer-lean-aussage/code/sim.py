"""Independent simulation: only the two integral equations, no formula for the wave."""
import numpy as np, sys
def run(r, R, Q, T, dt, past):
    """past(u) = infections per unit of time at u < 0. Q = 'fixed' or 'sirs'."""
    h = int(round(1/dt)); w = int(round(r/dt)); N = int(round(T/dt))
    J = np.zeros(w + N + 1); J[:w] = past((np.arange(w) - w + .5)*dt)
    P = np.concatenate([[0], np.cumsum(J[:w])*dt]); P = np.concatenate([P, np.zeros(N + 1)])
    c = 2/r; y = z = 0.
    if Q == 'sirs':
        for k in range(w): y, z = y + dt*(J[k] - c*y), z + dt*(c*y - c*z)
    S = np.zeros(N); F = np.zeros(N)
    for k in range(N):
        i = w + k
        S[k] = 1 - (P[i] - P[i - w]) if Q == 'fixed' else 1 - y - z
        # implicit trapezoid in J for second order in F and S
        F[k] = R*(P[i] - P[i - h])
        j = S[k]*F[k]
        for _ in range(3):                      # value in the middle of the step
            Fm = F[k] + R*dt/2*(j - J[i - h]); Sm = S[k] - dt/2*(j - J[i - w]) if Q == 'fixed' else S[k] - dt/2*(j - c*z)
            j = Sm*Fm
        J[i] = j; P[i + 1] = P[i] + j*dt
        if Q == 'sirs': y, z = y + dt*(j - c*y), z + dt*(c*y - c*z)
    return S, F
def report(name, S, F, dt, r, R):
    n = len(S); tail = S[int(.9*n):]; f = F[int(.9*n):]
    up = [i for i in range(1, len(tail)) if tail[i - 1] < (tail.max() + tail.min())/2 <= tail[i]] if np.ptp(tail) > 1e-4 else []
    per = np.mean(np.diff(up))*dt if len(up) > 2 else float('nan')
    print(f"{name}: S {tail.min():.4f}..{tail.max():.4f} (1/R0 = {1/R:.4f}), F {f.min():.4f}..{f.max():.4f} ((R0-1)/r = {(R-1)/r:.4f}), period {per:.4f}", flush=True)

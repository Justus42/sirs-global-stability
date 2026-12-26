"""Finite stage models written from the verbal description of the schedules, no formula of PR 319 inside the models.
Clock and calendar run through N stages at rate N per unit time (mean interval 1, Erlang distributed, cv = 1/sqrt(N)).
  restart : state = clock stage j; booster at stage N -> 0; recovery -> 0.              (N + 1 equations)
  calendar: state = (date stage i, clock stage j); every step moves both by one; date N -> (0, 0);
            infected people keep their date stage and are vaccinated on their date only if not infected at that time;
            recovery -> (i, 0). Protection runs from RECOVERY, i.e. this is not variant K of SATZ.md, section 5.
  all-or-nothing (theorem A): state = (clock stage, susceptible yes/no), protection lost at constant rate w0.
The equilibrium is computed for a given force F, R0 = beta / gamma follows. Eigenvalues of the exact Jacobian.
Theorem A is compared with the damping -(F+m+w0)/2. First line of each block: also N = 400 for restart (cv 0.05)."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
import numpy as np


def leading(J, k=1):
    z = np.linalg.eigvals(J)
    z = z[(np.abs(z) > 1e-7) & (z.imag > 1e-6)]
    return z[np.argsort(-z.real)][:k]


def infection_mode(J, N):
    """leading oscillation without the N modes N (exp(2 pi i k / N) - 1) of the date distribution itself, on which
    infection has no influence (they only say how fast an uneven distribution of dates over the population mixes)"""
    z = np.linalg.eigvals(J); z = z[z.imag > 1e-6]
    ph = N * (np.exp(2j * np.pi * np.arange(N) / N) - 1)
    z = z[np.abs(z[:, None] - ph).min(1) > 1e-5]
    return z[np.argmax(z.real)]


def restart(sig, F, g):
    N = len(sig)
    A = np.diag(-N - F * sig) + np.diag(np.full(N - 1, float(N)), -1)
    A[0, N - 1] += N
    # A x + e0 g y = 0
    x = np.linalg.solve(A, -np.eye(N)[0]) * g; y = 1 / (1 + x.sum()); x *= y       # x for y = 1, normalised
    b = F / y
    J = np.zeros((N + 1, N + 1)); J[:N, :N] = A; J[0, N] += g
    J[:N, N] += -b * sig * x; J[N, :N] = F * sig; J[N, N] = b * (sig @ x) - g
    assert abs(J[N, N]) < 1e-8 * g
    return J, b / g, y


def calendar(sig, F, g):
    N = len(sig); idx = {}
    for i in range(N):
        for j in range(i + 1):
            idx[i, j] = len(idx)
    n = len(idx); A = np.zeros((n + N, n + N)); s = np.zeros(n)
    for (i, j), k in idx.items():
        s[k] = sig[j]
        A[k, k] -= N + F * sig[j]; A[n + i, k] += F * sig[j]
        A[idx[i + 1, j + 1] if i < N - 1 else 0, k] += N
    for i in range(N):
        A[n + i, n + i] -= g + N; A[n + (i + 1) % N, n + i] += N; A[idx[i, 0], n + i] += g
    M = A.copy(); M[-1] = 1; x = np.linalg.solve(M, np.eye(n + N)[-1])
    y = x[n:].sum(); b = F / y
    J = A.copy(); inf = b * s * x[:n]                               # d/dy of the infection flow
    col = np.zeros(n + N); col[:n] = -inf
    for (i, j), k in idx.items():
        col[n + i] += inf[k]
    J[:, n:] += col[:, None]
    return J, b / g, y


def all_or_nothing(N, w0, F, g):
    n = 2 * N; A = np.zeros((n, n))                                 # 0..N-1 protected, N..2N-1 susceptible
    for j in range(N):
        A[j, j] -= N + w0; A[N + j, j] += w0; A[N + j, N + j] -= N + F
        if j < N - 1:
            A[j + 1, j] += N; A[N + j + 1, N + j] += N
        else:
            A[0, j] += N; A[0, N + j] += N
    s = np.r_[np.zeros(N), np.ones(N)]
    x = np.linalg.solve(A, -np.eye(n)[0]) * g; y = 1 / (1 + x.sum()); x *= y; b = F / y
    J = np.zeros((n + 1, n + 1)); J[:n, :n] = A; J[0, n] = g; J[:n, n] -= b * s * x; J[n, :n] = F * s; J[n, n] = b * (s @ x) - g
    m = N * x[-1] / x[N:].sum()
    return J, b / g, -(F + m + w0) / 2


def ramp(N, q, where, width):
    a = (np.arange(N) + .5) / N
    return q + (1 - q) * np.clip((a - where) / width + .5, 0, 1) ** 2 * (3 - 2 * np.clip((a - where) / width + .5, 0, 1))


if __name__ == "__main__":
    print(__doc__)
    gs = (52, 260, 2600, 26000)
    print("Theorem E against F: same curve sigma, same Erlang spread, growth per interval of the leading oscillation")
    for q, where, N, F in ((.3, .7, 36, .02), (.3, .7, 36, .3), (.5, .6, 36, .02), (.5, .7, 30, 1.), (0., .7, 36, .02)):
        s = ramp(N, q, where, .1)
        r = [leading(restart(s, F, g)[0])[0] for g in gs]
        c = [infection_mode(calendar(s, F, g)[0], N) for g in gs]
        print(f" q={q} loss at {where} N={N} (cv {N**-.5:.3f}) F={F}, R0 {restart(s, F, 1e5)[1]:.3f} / {calendar(s, F, 1e5)[1]:.3f}")
        print("   gamma    " + " ".join(f"{g:>14}" for g in gs))
        s4 = ramp(400, q, where, .1)
        print("   N=400    " + " ".join(f"{z.real:+6.3f}{z.imag:+7.2f}i" for z in (leading(restart(s4, F, g)[0])[0] for g in gs)))
        print("   restart  " + " ".join(f"{z.real:+6.3f}{z.imag:+7.2f}i" for z in r))
        print("   calendar " + " ".join(f"{z.real:+6.3f}{z.imag:+7.2f}i" for z in c))
    print("\nLimit of theorem E: step sigma at 2/3, q = 0.3, F = 0.001, gamma = 1e8. Zero of formula (4): 1.0219+9.1603i")
    for N in (240, 600, 1500):
        s = np.where((np.arange(N) + .5) / N < 2 / 3, .3, 1.)
        z = np.linalg.eigvals(restart(s, .001, 1e8)[0]); z = z[np.argmin(np.abs(z - (1.0219 + 9.1603j)))]
        print(f"  N={N:5d}: {z.real:+.4f}{z.imag:+.4f}i")
    print("\nTheorem A: Erlang interval, exponential protection w0; fast mode against -(F+m+w0)/2; number of growing modes")
    for N, w0, F in ((9, 1., .5), (25, 1., 1.), (100, .5, .5), (200, 1., 2.)):
        out = []
        for g in (1e2, 1e3, 1e4, 1e5, 1e6):
            J, R0, d = all_or_nothing(N, w0, F, g)
            z = np.linalg.eigvals(J); z = z[np.abs(z) > 1e-7]; f = z[np.argmin(np.abs(z - (d + 1j * np.sqrt(F * g))))]
            out.append(f"{f.real:+.4f} ({(z.real > 0).sum()})")
        print(f" N={N} w0={w0} F={F} R0={R0:.2f}: " + "  ".join(out) + f"   predicted {d:+.4f}")

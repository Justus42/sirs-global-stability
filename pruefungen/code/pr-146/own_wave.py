"""Own computation of the wave by another method: Newton in Fourier space over one period, no steps in time.
A wave with z_j(t + tau) = z_{j-1}(t) is z_j(t) = Z(t - j tau) with Z of period L = 200 tau, so
  Z'/Z = m (1/Z(t) - 1/(Q Z)(t + tau)),   Q'/Q = c (1/Q - Z).
Starts: random waves with three modes. The certified wave is only read for the comparison at the end.
Usage: own_wave.py FOLDER_OF_CERTIFICATE"""
import sys
import numpy as np
from decode import load

n, m, c = 200, .1995, .002847


def system(N):
    k = np.fft.fftfreq(N, 1/N)*2j*np.pi; k[N//2] = 0
    return np.real(np.fft.ifft(k[:, None]*np.fft.fft(np.eye(N), axis=0), axis=0)), np.arange(N), (np.arange(N) + N//n) % N


def newton(u, w, L, steps, tol=1e-11, say=False):
    N = len(u); Dm, I, J = system(N); i0 = u.argmax()
    def res(u, w, L):
        z, q = np.exp(u), np.exp(w); return np.r_[Dm@u - L*m*(1/z - 1/(z*q)[J]), Dm@w - L*c*(1/q - z), (Dm@u)[i0]]
    r = res(u, w, L)
    for it in range(steps):
        z, q = np.exp(u), np.exp(w); e = 1/(z*q)[J]; A = np.zeros((2*N+1, 2*N+1)); A[:N, :N] = Dm; A[N:2*N, N:2*N] = Dm
        A[I, I] += L*m/z; A[I, J] -= L*m*e; A[I, N+J] -= L*m*e; A[N+I, N+I] += L*c/q; A[N+I, I] += L*c*z
        A[:N, 2*N] = -m*(1/z - e); A[N:2*N, 2*N] = -c*(1/q - z); A[2*N, :N] = Dm[i0]
        
        try: d = np.linalg.solve(A, -r)
        except np.linalg.LinAlgError: return None
        h = 1.
        while h > 1e-3:
            v = u + h*d[:N], w + h*d[N:2*N], L + h*d[2*N]
            if abs(h*d[:2*N]).max() < 2:
                r1 = res(*v)
                if np.linalg.norm(r1) < (1 - h/4)*np.linalg.norm(r) or abs(d).max() < 1e-7: break
            h /= 2
        else: return None
        u, w, L = v; r = r1
        if say: print('  N=%d Newton %d: residual %.1e, step %.1e, tau - 1 = %.10e' % (N, it, abs(r).max(), abs(d).max(), L/n - 1), flush=True)
        if abs(d).max() < tol: return u, w, L
        if not 20 < L < 2000: return None
    return None


def qof(u, L):
    """Q from Q' = L c (1 - Z Q), linear."""
    Dm, _, _ = system(len(u)); return np.log(np.maximum(np.linalg.solve(Dm + L*c*np.diag(np.exp(u)), L*c*np.ones(len(u))), .2))


def fine(u, N):
    f = np.fft.rfft(u); g = np.zeros(N//2+1, complex); g[:len(f)-1] = f[:-1]; return np.fft.irfft(g, N)*N/len(u)


D = load(sys.argv[1]); S = 2**68; W = D['waves']
z0 = np.array([w['z'][0]/S for w in W[0]]); q0 = np.array([w['q'][0]/S for w in W[0]])
lean_u, lean_w = np.roll(np.log(z0)[::-1], 1), np.roll(np.log(q0)[::-1], 1)   # Z(j tau) = z_{-j}(0)
sols = []
rng = np.random.default_rng(1); g = np.arange(n)/n
for trial in range(60):
    a = rng.uniform(.5, 1.8); u = a*np.cos(2*np.pi*g)
    for k in (2, 3): u += a*rng.normal(0, .35/(k-1))*np.cos(2*np.pi*k*g + rng.uniform(0, 6.3))
    L = rng.uniform(100, 300); u = u - np.log(np.exp(u).mean()); s = newton(u, qof(u, L), L, 40)
    if s and np.ptp(s[0]) > .01 and not any(abs(s[2] - t[2]) < 1e-6 for t in sols):
        sols.append(s); print('start %d: on 200 points a solution with tau - 1 = %.6e, range of log z %.4f' % (trial, s[2]/n - 1, np.ptp(s[0])), flush=True)
for u, w, L in sols:
    for N in (400, 800, 1600):
        s = newton(fine(u, N), fine(w, N), L, 8, 1e-10, say=N == 1600)
        if s is None: print('tau - 1 = %.3e: no solution on %d points nearby, so an artefact of the coarse grid' % (L/n - 1, N)); break
        u, w, L = s
    else:
        f = abs(np.fft.rfft(u))
        # best shift in time against the Lean start, by Fourier interpolation
        kk = np.arange(len(f))
        def at(v, s): return np.fft.irfft(np.fft.rfft(v)*np.exp(2j*np.pi*kk*s), 1600)[::8]
        dist = lambda s: max(abs(at(u, s) - lean_u).max(), abs(at(w, s) - lean_w).max())
        grid = np.arange(1600)/1600; s0 = min(grid, key=dist); h = 1/1600
        for _ in range(60):
            s0 = min((s0 - h, s0, s0 + h), key=dist); h *= .7
        print('tau - 1 own %.12e, Lean %.12e' % (L/n - 1, D['T']/S - 1), '| tail of the Fourier series %.0e' % (f[-9:-1].max()/f.max()),
              '| largest distance of log z, log q to the Lean start after the best shift: %.1e' % dist(s0))

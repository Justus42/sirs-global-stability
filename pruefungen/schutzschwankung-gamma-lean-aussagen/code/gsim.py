"""Usage: gcc -Ofast -shared -fPIC -o gsim.so gsim.c -lm; python gsim.py ./gsim.so
Gamma distributed protection of shape k, random infectivity (one or two pulses), random past. Rate r = 1. Plus the kernel N of
the proof sketch: positive and falling, and -N' by the closed formula of the report."""
import ctypes, sys, numpy as np
from scipy.special import gammaincc, gamma as G
from scipy.stats import gamma as Ga
from scipy.optimize import brentq
lib = ctypes.CDLL(sys.argv[1]); A = np.ctypeslib.ndpointer(float); lib.run.argtypes = [ctypes.c_int, ctypes.c_int, A, ctypes.c_int, A, ctypes.c_double, ctypes.c_double, A, A]
def one(k, R, rng, T=1000., dt=.02):
    H = int(22/dt); P = np.zeros(H + 1); e = np.arange(H + 1)*dt
    prim = lambda a: k*(1 - gammaincc(k + 1, a)) + a*gammaincc(k, a)                    # integral of P from 0 to a
    P[1:] = np.diff(prim(e)); lam = np.zeros(H + 1)
    for _ in range(rng.integers(1, 3)):
        a = rng.uniform(0, min(4*k, 6)); w = np.exp(rng.uniform(np.log(.04), np.log(2))); i = 1 + int(a/dt); lam[i:i + 1 + int(w/dt)] += rng.uniform(.2, 1)
    lam *= R/lam.sum(); L = np.nonzero(lam)[0].max()
    J = np.zeros(H + int(T/dt)); J[:H] = np.repeat(rng.uniform(0, 1, 44), H//44 + 1)[:H]*(.02 + (rng.uniform(0, 1, 44).repeat(H//44 + 1)[:H] > .5))
    J[:H] *= rng.uniform(.2, 1)/max((P[1:]*J[:H][::-1]).sum(), 1e-9); out = np.zeros(3)
    lib.run(int(T/dt), H, P, L, lam*1., dt, R, J, out)
    # equilibrium of the equations with time step dt; it tends to S = 1/R for dt -> 0
    j = brentq(lambda j: (1 - P.sum()*j)*-np.expm1(-R*j*dt)/dt - j, 1e-9*1/P.sum(), 1/P.sum())
    return out[0], out[1], out[2]/R/(1 - P.sum()*j) - 1
if __name__ == "__main__":
    rng = np.random.default_rng(5)
    for lo, hi, n in ((.05, .3, 60), (.3, 1, 60), (1, 1.9, 60), (1.9, 2, 60), (5, 8, 60)):
        first, again, wave, off = 0, [], [], 0.
        for k, R in zip(rng.uniform(lo, hi, n), np.exp(rng.uniform(np.log(1.2), np.log(8), n))):
            state = rng.bit_generator.state; x = one(k, R, rng)
            if x[1] <= 1e-3: first += 1
            else:                                        # the same run, eight times as long
                after = rng.bit_generator.state; rng.bit_generator.state = state; x = one(k, R, rng, T=8000.); rng.bit_generator.state = after
                (again if x[1] <= 1e-3 else wave).append((k, R, x[0], x[1]))
            if x[1] <= 1e-3: off = max(off, abs(x[2]))
        print(f"shape {lo} to {hi}: {n} runs, settled at time 1000: {first}, only at time 8000: {len(again)}, not settled at time 8000: {len(wave)}; settled runs differ from the equilibrium of the scheme by at most {off:.1e} (relative)")
        for x in wave: print("   not settled: k = %.3f, R0 = %.3f, width of S * R0 at time 3200 to 4000: %.4f, at time 7200 to 8000: %.4f" % x, flush=True)
    t = np.geomspace(1e-4, 40, 4001)
    print("N for 1 < k < 2 (r = 1): smallest N, largest increase on the grid, error of -N' = H - g + (k-1) g / t")
    for k in (1.01, 1.3, 1.7, 1.99):
        q = 2 - k; g = Ga.pdf(t, q); H = Ga.sf(t, q); tail = q*Ga.sf(t, q + 1) - t*H; N = g - 2*H + tail; phi = H - g + (k - 1)*g/t
        num = -np.gradient(N, t, edge_order=2); sel = slice(5, -5)
        print(f"  k = {k}: {N.min():.2e}, {np.diff(N).max():.2e}, relative {np.max(abs(num - phi)[sel]/(abs(phi)[sel] + 1e-12)):.1e}")
    print("N = u - 1/T for k < 1 (r = 1): N(t) = int_1^oo e^{-ts} sin(k pi) w^k / (pi (1 - 2 w^k cos k pi + w^{2k})) ds, w = s - 1; check of its Laplace transform")
    from scipy.integrate import quad
    for k in (.1, .5, .9):
        for z in (.3, 2.):
            f = lambda y: np.exp(y)*np.sin(k*np.pi)*np.exp(k*y)/(np.pi*(1 - 2*np.exp(k*y)*np.cos(k*np.pi) + np.exp(2*k*y)))/(np.exp(y) + 1 + z)
            v = quad(f, -80, 0, limit=400)[0] + quad(f, 0, 300, limit=800)[0]
            print(f"  k = {k}, z = {z}: {v:.8f} and {1/((1 + z)**k - 1) - 1/(k*z):.8f}")

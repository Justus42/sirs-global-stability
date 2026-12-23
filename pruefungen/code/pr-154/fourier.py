"""Method 1: rotating wave of one pair in Fourier space, no time steps, no input from the pull request.

Unknown: new infections J_M(t), J_C(t) on N grid points of one period, and the period T.
Given J, each city is linear with constant coefficients:  v = r/(r+D) J,  p - 1 = H(D)(J - 1),
H = -F (D(r+e+D) + L)/((A+D)(r+D)(e+D)),  D = d/dt,  L = re - gamma delta (computed without cancellation).
Closing: J_M = p_M * v_C(t + T/n),  J_C = p_C * v_M.
"""
import sys, numpy as np, scipy.linalg as sl
import model

n = model.N_PAIRS


def pars(M=model.M, C=model.C):
    _, eq = model.equilibrium(M, C)
    out = []
    for k, c in (("M", M), ("C", C)):
        r, e, L = model.derived(c)
        out.append([float(s) for s in (eq[k]["A"], eq[k]["F"], eq[k]["B"], r, e, L)])
    return out


def symbols(par, w, s=0.0):
    A, F, B, r, e, L = par
    D = 1j * w + s
    return -F * (D * (r + e + D) + L) / ((A + D) * (r + D) * (e + D)), r / (r + D), e / (e + D)


def circ(sym):
    c = np.fft.ifft(sym).real
    return sl.circulant(c)


def dsym(par, w):
    """d/dT of the symbols at fixed s = t/T times T (omega = 2 pi k/T): -omega d/domega"""
    h = 1e-6
    f = lambda q: symbols(par, w * q)
    a, b = f(1 + h), f(1 - h)
    return [-(x - y) / (2 * h) for x, y in zip(a, b)]


class Wave:
    def __init__(self, N, P, n=n):
        self.N, self.P, self.n = N, P, n
        self.k = np.fft.fftfreq(N, 1 / N)

    def parts(self, JM, JC, T):
        w = 2 * np.pi * self.k / T
        ap = lambda s, J: np.fft.ifft(s * np.fft.fft(J)).real
        (HM, VM, _), (HC, VC, _) = symbols(self.P[0], w), symbols(self.P[1], w)
        sh = np.exp(2j * np.pi * self.k / self.n)
        if self.N % 2 == 0:                       # Nyquist mode: keep operators real
            for s in (HM, VM, HC, VC, sh):
                s[self.N // 2] = s[self.N // 2].real
        return HM, VM, HC, VC, sh, ap

    def res(self, X, jac=False):
        N, T = self.N, X[-1]
        JM, JC = X[:N], X[N:2 * N]
        HM, VM, HC, VC, sh, ap = self.parts(JM, JC, T)
        pM, pC = 1 + ap(HM, JM - 1), 1 + ap(HC, JC - 1)
        vM, ph = ap(VM, JM), ap(VC * sh, JC)
        R = np.concatenate([JM - pM * ph, JC - pC * vM])
        if not jac:
            return R
        I = np.eye(N)
        w = 2 * np.pi * self.k / T
        (dHM, dVM, _), (dHC, dVC, _) = dsym(self.P[0], w), dsym(self.P[1], w)
        G = np.zeros((2 * N + 1, 2 * N + 1))
        G[:N, :N] = I - ph[:, None] * circ(HM)
        G[:N, N:2 * N] = -pM[:, None] * circ(VC * sh)
        G[N:2 * N, :N] = -pC[:, None] * circ(VM)
        G[N:2 * N, N:2 * N] = I - vM[:, None] * circ(HC)
        G[:N, -1] = -(ap(dHM, JM - 1) * ph + pM * ap(dVC * sh, JC)) / T
        G[N:2 * N, -1] = -(ap(dHC, JC - 1) * vM + pC * ap(dVM, JM)) / T
        dJ = np.fft.ifft(2j * np.pi * self.k * np.fft.fft(JM)).real
        G[-1, :N] = dJ / np.linalg.norm(dJ)       # phase condition: step orthogonal to the time shift
        return np.append(R, 0.0), G

    def newton(self, X, it=60, tol=1e-12, verbose=False, damp=True):
        S = np.ones(2 * self.N)
        for q in range(it):
            R, G = self.res(X, True)
            d = np.linalg.solve(G, -R)
            a, r0 = 1.0, np.linalg.norm(R)
            while damp and a > 1e-4:
                Y = X + a * d
                if 0.02 < Y[-1] < 50 and np.linalg.norm(self.res(Y)) < (1 - 0.3 * a) * r0:
                    break
                a /= 2
            if damp and a <= 1e-4 and r0 > 1e-11:
                return X, r0, False
            if damp and a <= 1e-4:                # residual already at rounding level
                return X, np.abs(self.res(X)).max(), True
            X = X + a * d
            st = np.abs(a * d).max()
            if verbose:
                print(f"   it {q} |R| {r0:.2e} step {st:.2e} a {a:.3g} T {X[-1]:.12f}", flush=True)
            if a == 1 and (st < tol * 100 or r0 < 1e-12):
                return X, np.abs(self.res(X)).max(), True
        return X, r0, False

    def state(self, X):
        """p, v, u of M and C on the grid (complex-free)"""
        N, T = self.N, X[-1]; w = 2 * np.pi * self.k / T; out = []
        for J, par in ((X[:N], self.P[0]), (X[N:2 * N], self.P[1])):
            H, V, U = symbols(par, w)
            f = lambda s, g: np.fft.ifft(s * np.fft.fft(g)).real
            out += [1 + f(H, J - 1), f(V, J), f(V * U, J)]
        return np.array(out)


def resample(X, N):
    M = (len(X) - 1) // 2
    from scipy.signal import resample as rs
    return np.concatenate([rs(X[:M], N), rs(X[M:2 * M], N), X[-1:]])


def driven(par, ph, T):
    """periodic response of one city to the pressure ph (linear problem for J)"""
    N = len(ph); k = np.fft.fftfreq(N, 1 / N); H, V, _ = symbols(par, 2 * np.pi * k / T)
    for s in (H, V):
        s[N // 2] = s[N // 2].real
    A = np.eye(N) - ph[:, None] * circ(H)
    J = np.linalg.solve(A, ph * (1 - circ(H).sum(1)))
    return J, np.fft.ifft(V * np.fft.fft(J)).real

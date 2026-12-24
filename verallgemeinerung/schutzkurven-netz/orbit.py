"""Periodic courses of a general network solved directly (Fourier collocation + Newton).
Relative variables v_i=y_i/y_i*, phi_i = sum_j m_ij v_j (rows of m sum to 1), time physical:
 v_i' = g_i (s_i phi_i - v_i),  s_i = 1 - kappa_i[(v_i-1) + g_i * P_i*(v_i-1)],   P_i survival function of the immune period (atoms tau,p)."""
import numpy as np
class Net:
    def __init__(self, m, g, ka, laws, N):
        self.m, self.g, self.ka, self.laws, self.N, self.n = np.array(m, float), np.array(g, float), np.array(ka, float), laws, N, len(g)
        self.k = np.fft.fftfreq(N, 1/N); self.F = np.fft.fft(np.eye(N), axis=0); self.Fi = np.conj(self.F)/N
        kk = self.k.copy(); 
        if N % 2 == 0: kk[N//2] = 0
        self.D = (self.Fi@(2j*np.pi*kk[:, None]*self.F)).real
    def M(self, i, L, scale=1.):
        """matrix of f -> f + g P*f for period L"""
        tau, p = self.laws[i]; w = 2*np.pi*self.k/L; z = w == 0; l = 1j*np.where(z, 1, w)
        P = np.where(z, scale*(p@tau), (1-np.exp(-np.outer(l, tau*scale))@p)/l)
        return (self.Fi@((1+self.g[i]*P)[:, None]*self.F)).real
    def residual(self, a, L, scale=1., jac=True):
        n, N = self.n, self.N; a = a.reshape(n, N); v = np.exp(a); phi = self.m@v; R = np.zeros((n, N)); J = np.zeros((n*N, n*N+1)) if jac else None; S = []
        for i in range(n):
            Mi = self.M(i, L, scale); s = 1-self.ka[i]*(Mi@(v[i]-1)); S.append(s); q = s*phi[i]/v[i]
            R[i] = self.D@a[i]/L-self.g[i]*(q-1)
            if jac:
                b = slice(i*N, (i+1)*N); J[b, b] += self.D/L
                J[b, b] += self.g[i]*self.ka[i]*(phi[i]/v[i])[:, None]*Mi*v[i][None]+np.diag(self.g[i]*q)
                for j in range(n): J[b, slice(j*N, (j+1)*N)] -= np.diag(self.g[i]*s/v[i]*self.m[i, j]*v[j])
                e = 1e-6*L; dM = (self.M(i, L+e, scale)-self.M(i, L-e, scale))/(2*e)
                J[b, -1] = -(self.D@a[i])/L**2+self.g[i]*self.ka[i]*(phi[i]/v[i])*(dM@(v[i]-1))
        return R.ravel(), J, np.array(S)
    def solve(self, a, L, amp, scale0=1., it=40, tol=1e-11, verbose=False):
        """fixes the first cosine coefficient of a_0 (=amp) and phase (sine =0); unknown: a, L, scale of all immune periods (scale<1 = inside criterion)"""
        n, N = self.n, self.N; t = 2*np.pi*np.arange(N)/N; sc = scale0; a = a.ravel().copy()
        for k in range(it):
            R, J, S = self.residual(a, L, sc); h = 1e-6
            Js = (self.residual(a, L, sc+h, False)[0]-self.residual(a, L, sc-h, False)[0])/(2*h)
            c1, s1 = np.zeros(n*N), np.zeros(n*N); c1[:N] = 2*np.cos(t)/N; s1[:N] = 2*np.sin(t)/N
            A = np.block([[J, Js[:, None]], [c1[None], np.zeros((1, 2))], [s1[None], np.zeros((1, 2))]])
            rr = np.concatenate([R, [c1@a-amp, s1@a]]); e = abs(rr).max()
            if verbose: print(k, e, L, sc)
            if e < tol: return a.reshape(n, N), L, sc, S, e
            d = np.linalg.solve(A, -rr); f = min(1, .5/abs(d[:-2]).max(), .1*L/abs(d[-2]), .1/abs(d[-1])); a += f*d[:-2]; L += f*d[-2]; sc += f*d[-1]
        return None

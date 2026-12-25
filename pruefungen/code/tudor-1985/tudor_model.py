"""Tudor (1985), Math. Biosci. 73, 131-147: equations (2.3), (2.4), matrix A of p. 139.

Transcribed from the scanned pages 136-139. Works with any number type
(Fraction, float). Groups are numbered 0..n-1 here, 1..n in the paper.

  mix_i = sum_j lam[i][j] * N_j / N_i * I_j
  S_i'  = -mix_i S_i + in_i - (rho_i+mu_i+theta_i+eps_i) S_i - eps_i I_i + eps_i
  I_i'  =  mix_i S_i + g_i I_{i-1} - (rho_i+mu_i+gam_i) I_i
  in_1  = (1-phi) (rho_1+mu_1)   by (2.3a),   in_i = g_i S_{i-1},
  g_i   = rho_{i-1} N_{i-1} / N_i = rho_i + mu_i   by (2.3b).
"""


class Tudor:
    def __init__(self, N, rho, mu, gam, lam, theta=None, eps=None, phi=0):
        n = len(N)
        self.n, self.N, self.rho, self.mu, self.gam, self.lam = n, N, rho, mu, gam, lam
        self.theta = theta or [0] * n
        self.eps = eps or [0] * n
        self.phi = phi
        self.w = [[lam[i][j] * N[j] / N[i] for j in range(n)] for i in range(n)]
        self.g = [0] + [rho[i - 1] * N[i - 1] / N[i] for i in range(1, n)]

    def group_size_defects(self):
        """(2.3b) and rho_n = 0; all entries must vanish. (2.3a) fixes the births."""
        d = [self.g[i] - (self.rho[i] + self.mu[i]) for i in range(1, self.n)]
        return d + [self.rho[-1]]

    def rhs(self, x):
        n = self.n
        S, I = x[:n], x[n:]
        dS, dI = [], []
        for i in range(n):
            mix = sum(self.w[i][j] * I[j] for j in range(n))
            out = self.rho[i] + self.mu[i]
            inS = (1 - self.phi) * out if i == 0 else self.g[i] * S[i - 1]
            inI = 0 if i == 0 else self.g[i] * I[i - 1]
            e = self.eps[i]
            dS.append(-mix * S[i] + inS - (out + self.theta[i] + e) * S[i] - e * I[i] + e)
            dI.append(mix * S[i] + inI - (out + self.gam[i]) * I[i])
        return dS + dI

    def jacobian(self, x):
        n = self.n
        S, I = x[:n], x[n:]
        J = [[0] * (2 * n) for _ in range(2 * n)]
        for i in range(n):
            mix = sum(self.w[i][j] * I[j] for j in range(n))
            out = self.rho[i] + self.mu[i]
            e = self.eps[i]
            J[i][i] += -mix - (out + self.theta[i] + e)
            J[i][n + i] += -e
            J[n + i][i] += mix
            J[n + i][n + i] += -(out + self.gam[i])
            for j in range(n):
                J[i][n + j] += -self.w[i][j] * S[i]
                J[n + i][n + j] += self.w[i][j] * S[i]
            if i > 0:
                J[i][i - 1] += self.g[i]
                J[n + i][n + i - 1] += self.g[i]
        return J

    def disease_free(self):
        """Corollary 3.3."""
        S = []
        for i in range(self.n):
            out = self.rho[i] + self.mu[i]
            inS = (1 - self.phi) * out if i == 0 else self.g[i] * S[i - 1]
            S.append((inS + self.eps[i]) / (out + self.theta[i] + self.eps[i]))
        return S

    def matrix_A(self):
        """Matrix A of p. 139; S(A) is the largest real part of its eigenvalues."""
        S = self.disease_free()
        n = self.n
        A = [[self.w[i][j] * S[i] for j in range(n)] for i in range(n)]
        for i in range(n):
            A[i][i] -= self.rho[i] + self.mu[i] + self.gam[i]
            if i > 0:
                A[i][i - 1] += self.g[i]
        return A

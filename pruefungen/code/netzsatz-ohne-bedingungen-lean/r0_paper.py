"""arXiv 2202.02993v2 prints R0 with the removal rates of the infected city i (row of the matrix). F V^-1, written
out in the proof of the same lemma, needs those of the infecting city j (column), as in the repository. Both agree
if all mu are equal. Two examples with different mu; both infection matrices are positive, as the paper assumes."""
import numpy as np
al, dA, dI, eps, n = 1.0, 0.5, 0.05, 1e-3, 2
BA = np.array([[eps, 1.6], [eps, eps]]); BI = np.array([[eps, eps], [0.9, eps]])
rho = lambda M: max(abs(np.linalg.eigvals(M)))
for ga, nu in ((0.1, 0.1), (0.0, 0.001)):          # second line: lifelong immunity, as in Theorem 14 there
    for mu in (np.array([0.01, 1.0]), np.array([1.0, 0.01]), np.array([0.3, 0.3])):
        S0 = (ga+mu)/(ga+mu+nu); r = al+dA+mu; g = dI+mu; Z = np.zeros((n, n))
        F = np.block([[S0[:, None]*BA, S0[:, None]*BI], [Z, Z]])
        V = np.block([[np.diag(r), Z], [-al*np.eye(n), np.diag(g)]])
        print(f"gamma={ga} mu={mu}  F V^-1 {rho(F@np.linalg.inv(V)):.4f}  repo {rho(S0[:,None]*(BA/r+BI*al/(r*g))):.4f}"
              f"  paper {rho((BA+al*BI/g[:,None])*(S0/r)[:,None]):.4f}  growth rate {max(np.linalg.eigvals(F-V).real):+.4f}")

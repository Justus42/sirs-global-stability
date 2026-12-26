"""Tudor's SIR model with n age groups (Math. Biosci. 73, 1985, eq. (2.4), eps_i = 0) and three examples.

All data are exact fractions, time unit one year.  N_i is the size of group i in "years of births"
(births per year = 1).  rho_i is computed from Tudor's balance (2.3b), so the balance holds exactly.
lam[i][j] is Tudor's lambda_ij: sufficient contacts per year of one infective of group j with group i.
"""
from fractions import Fraction as Q


def build(name, N, mu, theta, phi, gamma, lam):
    n = len(N)
    N = [Q(v) for v in N]
    mu = [Q(v) for v in mu]
    rho = []
    inflow = Q(1)                       # births per year
    for i in range(n - 1):
        out = inflow / N[i] - mu[i]     # rho_i + mu_i = inflow / N_i
        assert out > 0
        rho.append(out)
        inflow = out * N[i]
    rho.append(Q(0))                    # nobody leaves the last group by ageing
    mu.append(inflow / N[-1])           # deaths in the last group balance the inflow
    ex = dict(name=name, n=n, N=N, rho=rho, mu=mu, theta=[Q(v) for v in theta], phi=Q(phi),
              gamma=[Q(v) for v in gamma], lam=[[Q(v) for v in row] for row in lam])
    ex["d"] = [rho[i] + mu[i] for i in range(n)]
    ex["c"] = [[ex["lam"][i][j] * N[j] / N[i] for j in range(n)] for i in range(n)]
    return ex


def example_1():
    """Four contact rates, all others zero, no deaths before the last group."""
    return build("Example 1", [15, 10, 35, 15], [0, 0, 0], [0] * 4, 0, [26] * 4,
                 [[0, 0, 0, 104], [0, 52, 0, 0], [0, 130, 0, 0], [0, 0, 0, 156]])


def example_2():
    """Every parameter positive except eps_i and rho_4, which the model sets to zero."""
    h = Q(1, 2)
    return build("Example 2", [15, 10, 35, 15], [Q(1, 1000), Q(1, 1000), Q(1, 200)], [Q(1, 1000)] * 4, Q(1, 100),
                 [26] * 4, [[h, h, h, 200], [h, 52, h, h], [h, 200, h, h], [h, h, h, 200]])


def example_3():
    """Mutual contacts: lam_ij N_j = lam_ji N_i, all contact rates positive, no deaths before the last group."""
    N = [30, 1, 42, 2]
    m = [[Q(1, 100)] * 4 for _ in range(4)]     # contact intensity, symmetric
    m[0][3] = m[3][0] = Q(9)
    m[1][2] = m[2][1] = Q(5)
    m[1][1] = Q(55)
    m[3][3] = Q(50)
    lam = [[m[i][j] * N[i] for j in range(4)] for i in range(4)]
    return build("Example 3", N, [0, 0, 0], [0] * 4, 0, [26] * 4, lam)


EXAMPLES = [example_1, example_2, example_3]

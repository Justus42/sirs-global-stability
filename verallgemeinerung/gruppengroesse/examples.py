"""Exact parameters of the four examples (model (2) of Li, Wang, Jin, Yan, Zhao 2026, Delta_i = 0)."""
from fractions import Fraction as F

# A births, d natural death, g recovery, xi loss of immunity, al death from the disease,
# b contacts, tau transmission, phi = all candidate values of  sum b_j I_j / sum b_j N_j  at endemic equilibria
EXAMPLES = {
    "waves": dict(A=[1, 80], d=[1, 10], g=[5, 5], xi=[4, 4], al=[20, 500], b=[400, 400],
                  tau=[F(13, 40), 1], phi=[F(1, 40)]),
    "waves_equal_d": dict(A=[19511, 117039], d=[1, 1], g=[1, 50], xi=[2, 1], al=[200, 2000], b=[1500, 1500],
                          tau=[F(2, 5), 1], phi=[F(1, 40)]),
    "below_one": dict(A=[1, 7], d=[1, 1], g=[1, 1], xi=[3, 3], al=[0, 50], b=[40, 40],
                      tau=[F(1, 10), 1], phi=[F(2, 75), F(1, 5)]),
    "three": dict(A=[1023, 2332, 195], d=[1, 1, 1], g=[2, 5, 100], xi=[1, 4, 1], al=[0, 50, 0], b=[202] * 3,
                  tau=[F(3, 101), F(14, 101), 1], phi=[F(1, 150), F(1, 80), F(13, 289)]),
}

"""SAIRS with vaccination and disease deaths, one city or a network. Constant immigration, mass action.

x' = L - (mu+nu) x + dl z - J        mu: natural death rate of susceptible people
a' = J - r a                         r = al + ka + mu + da
y' = al a - rho y                    rho = ga + mu + dy
z' = ka a + ga y + nu x - e z        e = dl + mu + eta
J_i = x_i sum_j (WA_ij a_j + WI_ij y_j)

Everything is linear in J. That is what the city tests use. A city is a dict of rates; F = J*/x* > 0 is the
force of infection at the equilibrium. In a network every F > 0 can occur.
"""
import numpy as np

KEYS = ["mu", "nu", "dl", "al", "ka", "ga", "da", "dy", "eta"]


def derived(c):
    r = c["al"] + c["ka"] + c["mu"] + c["da"]
    rho = c["ga"] + c["mu"] + c["dy"]
    e = c["dl"] + c["mu"] + c["eta"]
    return r, rho, e


def city_G(c, s):
    """G(s): the response of -x to J is x* F G / J* ... ; x^ (relative) = -F G(s) j^ (relative)."""
    r, rho, e = derived(c)
    Q = (c["ka"] * (s + rho) + c["al"] * c["ga"]) / ((s + r) * (s + rho))
    return (s + e - c["dl"] * Q) / ((s + c["mu"] + c["nu"]) * (s + e) - c["dl"] * c["nu"])


def random_city(rng, spread=4.0, death=True, vacc=0.7):
    c = {k: float(np.exp(rng.uniform(-spread, spread))) for k in KEYS}
    c["eta"] = 0.0
    if rng.random() < 0.25:
        c["ka"] = 0.0
    if rng.random() > vacc:
        c["nu"] = 0.0
    if not death:
        c["da"] = c["dy"] = 0.0
    elif rng.random() < 0.5:
        c["da"] = 0.0
    return c

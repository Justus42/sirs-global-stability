"""Illustration with realistic death probabilities. Rates per year. The death probabilities come from the sources named
in BERICHT.md; all durations, the share that falls ill, the length of immunity and the vaccination rate are set by hand
in the usual order of magnitude and are not fitted to anything.
Per disease and R0: largest response in model I, C, B (above 1 would allow unstable networks), and, for one city in
model I, population size at the equilibrium relative to no disease, waiting time between waves and time in which a
disturbance shrinks to 1/e, with deaths and with the deaths switched off."""
import numpy as np

from examples import rule, turning
from model import KEYS, city_G, derived
from shares import W, response

MU = 1 / 70


def disease(first, ill, second, immunity, d1=0.0, d2=0.0, nu=0.1, mu=MU):
    """first, second: mean days in the stages; ill: share passing to the second stage among survivors of the first;
    d1, d2: probability to die of the disease in the first, second stage; immunity in years"""
    r, rho = 365 / first, 365 / second
    return dict(mu=mu, nu=nu, dl=1 / immunity, al=(1 - d1) * ill * r, ka=(1 - d1) * (1 - ill) * r, ga=(1 - d2) * rho,
                da=d1 * r, dy=d2 * rho, eta=0.0)


CASES = {
    "COVID-19, 0.3 % of the infected die": disease(5, 0.6, 7, 1, d2=0.00314 / 0.6),
    "COVID-19 at age 90, 20 % of the infected die": disease(5, 0.6, 7, 1, d2=0.203 / 0.6),
    "cholera, treated, 1 % of the ill die": disease(3, 0.25, 7, 1, d2=0.01),
    "cholera, untreated, 50 % of the ill die": disease(3, 0.25, 7, 1, d2=0.5),
    "typhoid-like, 2.5 % die, then 3 % carriers for 10 years": disease(28, 0.03, 3650, 2, d1=0.0249),
    "first stage kills 50 %, second stage 10 times longer": disease(5, 0.5, 50, 1, d1=0.5),
}


def equilibrium_force(c, R0):
    """one city, model I, both stages equally infectious: R0 = beta X (1/r + al/(r rho)) with X without disease"""
    r, rho, e = derived(c)
    X = 1 / (c["mu"] + c["nu"] - c["dl"] * c["nu"] / e)
    # x* = X / R0 and x* = X - G(0) F x*
    return (R0 - 1) / city_G(c, 0j).real, X


def one_city(c, R0):
    F, X = equilibrium_force(c, R0)
    r, rho, e = derived(c)
    x = X / R0
    a = F * x / r
    y = c["al"] * a / rho
    z = (c["ka"] * a + c["ga"] * y + c["nu"] * x) / e
    beta = F / (a + y)
    J = np.array([[-c["mu"] - c["nu"] - F, -beta * x, -beta * x, c["dl"]], [F, beta * x - r, beta * x, 0],
                  [0, c["al"], -rho, 0], [c["nu"], c["ka"], c["ga"], -e]])
    v = np.linalg.eigvals(J)
    w = v[abs(v.imag) > 1e-9]
    k = v[v.real.argmax()] if not len(w) else w[w.real.argmax()]
    return (x + a + y + z) * c["mu"], 2 * np.pi / abs(k.imag) if k.imag else np.inf, -1 / k.real, -1 / v.real.max(), F


def response_I(c, F):
    r, rho, _ = derived(c)
    s = 1j * W
    H = 1 / ((1 + s / r) * (1 + F * city_G(c, s)))
    return abs(H).max()


if __name__ == "__main__":
    for name, c in CASES.items():
        alive = {**c, "da": 0.0, "dy": 0.0, "ka": c["ka"] + c["da"], "ga": c["ga"] + c["dy"]}  # survive instead
        print(name)
        for R0 in (1.5, 3.0, 10.0):
            N, T, tau, slow, F = one_city(c, R0)
            _, T1, tau1, slow1, _ = one_city(alive, R0)
            g = [response_I(c, F)] + [max(q.max() for q in response(c, F, k, c["mu"])[1:]) for k in "CB"]
            print(f"   R0 {R0:4}: response I {g[0]:.6f} C {g[1]:.6f} B {g[2]:.6f}; population {N:.1%}; waves every "
                  f"{T:.2f} y, damped in {tau:.2f} y (without deaths {T1:.2f} y, {tau1:.2f} y); slowest part "
                  f"{slow:.1f} y ({slow1:.1f} y)")
        cu = {**c, "nu": 0.0}
        q = [turning(cu, c["mu"], s)[0] for s in (0.5, 1.0)]
        print(f"   model B without vaccination, smallest threshold number with infection: half of the infections from the "
              f"second stage {q[0]:.4f}, all {q[1]:.4f}; rule {rule(cu, c['mu'], .5):+.1f}, {rule(cu, c['mu'], 1.):+.1f}")

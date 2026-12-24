"""Small disturbances. For a city with force of infection F the relative response of a to an oscillating force is
H = 1/((1+s/r)(1+F G(s))), s = i w. If |H| <= 1 for all w and F, then no network of any size is unstable.
If |H| > 1 somewhere, a large ring of equal cities is unstable. Prints the largest |H|."""
import sys

import numpy as np

from model import city_G, derived, random_city


def worst(c, stages=0):
    """max over w and F of |H|^2, exact in F (quadratic), grid in w. stages > 0: control with that many immune
    stages in a row (no vaccination), a model that is known to have instabilities."""
    r, rho, e = derived(c)
    sc = [r, rho, e, c["mu"] + c["nu"], c["mu"], c["dl"]]
    w = np.exp(np.linspace(np.log(min(sc)) - 4, np.log(max(sc)) + 4, 4000))
    G = city_G(c, 1j * w)
    if stages:
        s, k = 1j * w, stages * e
        Q = (c["ka"] * (s + rho) + c["al"] * c["ga"]) / ((s + r) * (s + rho))
        G = (1 - Q * c["dl"] / e * (k / (s + k)) ** stages) / (s + c["mu"])
    m = np.where(G.real >= 0, 1.0, (G.imag / np.abs(G)) ** 2)
    h2 = 1 / ((1 + (w / r) ** 2) * m)
    k = np.argmax(h2)
    return h2[k], w[k], (-G.real[k] / abs(G[k]) ** 2 if G.real[k] < 0 else 0.0), G.real.min() < 0


def run(name, make, n, seed, stages=0):
    rng = np.random.default_rng(seed)
    best, neg, viol = (0, None), 0, 0
    for _ in range(n):
        c = make(rng)
        h, w, F, isneg = worst(c, stages)
        neg += isneg
        viol += h > 1 + 1e-9
        if h > best[0]:
            best = (h, c, w, F)
    print(f"{name}: cities {n}, Re G < 0 somewhere in {neg}, |H| > 1 in {viol}, largest |H|^2 {best[0]:.6f}")
    if viol:
        print("   ", {k: round(v, 5) for k, v in best[1].items()}, "w", best[2], "F", best[3])


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    run("no disease deaths", lambda g: random_city(g, death=False), n, 1)
    run("disease deaths da, dy >= 0", lambda g: random_city(g), n, 2)
    run("disease deaths, wide range", lambda g: random_city(g, spread=8), n, 3)

    def bad(g):
        c = random_city(g, death=False)
        # control: the infected and immune die more slowly than the susceptible
        t = g.uniform(0, 1)
        c["da"] = -t * c["mu"]
        c["dy"] = -t * c["mu"]
        c["eta"] = -t * c["mu"]
        return c

    run("no order: susceptible people die fastest", bad, n, 4)

    def recovdeath(g):
        c = random_city(g)
        c["eta"] = float(np.exp(g.uniform(-4, 4)))
        return c

    run("also extra deaths among the immune", recovdeath, n, 5)
    def quick(g):
        c = random_city(g, vacc=0)
        c["ka"] = float(np.exp(g.uniform(4, 10)))
        c["al"] = 1e-3 * c["ka"]
        c["ga"] = c["ka"]
        return c

    run("control: three immune stages", quick, n, 6, stages=3)

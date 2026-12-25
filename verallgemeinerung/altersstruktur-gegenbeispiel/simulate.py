"""Time-dependent simulation of the five-stage example (floating point, a hint, no proof).

Independent of cohort.py: follows every cohort along characteristics (age step = time step),
within a step the rates and J are constant and the 3x3 system is advanced with RK4.
"""
import sys
import numpy as np

LEN = [2, .3, .3, 1, 3]
B = [1, .001, .001, .01, .001]
G = [1, .001, 30, .5, .5]
W = [.001, 30, .001, .001, .001]
H = [1e-5, 1e-5, 1e-5, 1, 1e-5]
MU = .01


def grid(n_per_unit):
    d = 1 / n_per_unit
    idx = np.concatenate([np.full(round(l * n_per_unit), k) for k, l in enumerate(LEN)])
    pick = lambda x: np.array(x, float)[idx]
    age = d * np.arange(len(idx))
    return d, pick(B), pick(G), pick(W), pick(H), np.exp(-MU * (age + d / 2))


def step(s, i, r, J, d, b, g, w):
    f = lambda s, i, r: (-J * b * s + w * r, J * b * s - g * i, g * i - w * r)
    k1 = f(s, i, r)
    k2 = f(s + d/2*k1[0], i + d/2*k1[1], r + d/2*k1[2])
    k3 = f(s + d/2*k2[0], i + d/2*k2[1], r + d/2*k2[2])
    k4 = f(s + d*k3[0], i + d*k3[1], r + d*k3[2])
    return [x + d/6*(a + 2*p + 2*q + z) for x, a, p, q, z in zip((s, i, r), k1, k2, k3, k4)]


def run(J0, start, T, n, mosq):
    """start: 'free' = nobody infected, or a number = cohort profile for that constant J."""
    d, b, g, w, h, surv = grid(n)
    m = len(b)
    s, i, r = np.ones(m), np.zeros(m), np.zeros(m)
    if start != "free":
        x = (1., 0., 0.)
        for k in range(m):
            s[k], i[k], r[k] = x
            x = step(s[k], i[k], r[k], start, d, b[k], g[k], w[k])
    J, out = J0, []
    for t in range(round(T * n)):
        s1, i1, r1 = step(s, i, r, J, d, b, g, w)
        force = d * float(np.sum(h * surv * (i + i1) / 2))
        if mosq:
            lam = 3.1134 * force                       # J' = lam (2000 - J) - 20 J, exact step
            a = lam + 20
            J = lam * 2000 / a + (J - lam * 2000 / a) * np.exp(-a * d)
        else:
            J = 320 * force if t else J0
        s[1:], i[1:], r[1:] = s1[:-1], i1[:-1], r1[:-1]
        s[0], i[0], r[0] = 1, 0, 0
        if (t + 1) % round(T * n / 5) == 0:
            out.append(J)
    return out


if __name__ == "__main__":
    n = int(sys.argv[1]); mosq = sys.argv[2] == "mosq"
    print("steps per time unit", n, "mosquitoes" if mosq else "no mosquitoes, kappa = 320")
    for J0, st in ((.01, "free"), (1, "free"), (100, "free"), (2., 2.), (2.2, 2.2), (2.45, 2.45), (3., 3.), (100, 100.)):
        print(f"J(0) = {J0:6}, start {st!s:5}: J at T/5..T =", " ".join(f"{x:.4f}" for x in run(J0, st, 600, n, mosq)), flush=True)

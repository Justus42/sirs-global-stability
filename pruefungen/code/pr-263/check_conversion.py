"""Independent check of the conversion SIQRS <-> two immune stages (PR 263, section 3).

Standard library only. Parts 1-5 are exact (fractions); part 6 is floating point.

SIQRS (per city):  Q' = p*g*y - (eta+mu)*Q,  R' = (1-p)*g*y + eta*Q - (d+mu)*R,
                   inflow to x: mu*(1-x) + d*R
Theorem A:         z1' = g*y - (d1+mu)*z1,   z2' = d1*z1 - (d2+mu)*z2,  inflow mu*(1-x) + d2*z2
Theorem B:         z1' = g*y - (d1+e)*z1,    z2' = d1*z1 - d2*z2,       inflow e*z1 + d2*z2
"""
import random
from fractions import Fraction as F

random.seed(263)
N = 2000


def rate():
    return F(random.randint(1, 60), random.randint(1, 60))


def prob():
    b = random.randint(2, 60)
    return F(random.randint(1, b - 1), b)


def siqrs(p, g, eta, d, mu, y, Q, R):
    return p * g * y - (eta + mu) * Q, (1 - p) * g * y + eta * Q - (d + mu) * R


def two_state(g, d1, e, d2, mu, y, z1, z2):
    """Theorem B with births (mu = 0: theorem B; e = 0: theorem A)."""
    return g * y - (d1 + e + mu) * z1, d1 * z1 - (d2 + mu) * z2


# 1. p = 1 is theorem A
for _ in range(N):
    g, eta, d, mu, y, Q, R = (rate() for _ in range(7))
    assert siqrs(F(1), g, eta, d, mu, y, Q, R) == two_state(g, eta, F(0), d, mu, y, Q, R)
print("1. p = 1 is theorem A with d1 = eta, d2 = delta: exact,", N, "samples")

# 2. conversion of the report, also with a common death rate mu
for i in range(N):
    p, (g, eta, d, y) = prob(), (rate() for _ in range(4))
    mu = F(0) if i % 2 else rate()
    z1, z2 = (F(random.randint(-60, 60), 7) for _ in range(2))
    a = [[p, (d - eta) / d], [1 - p, eta / d]]
    Q, R = (r[0] * z1 + r[1] * z2 for r in a)
    dz = two_state(g, p * d, (1 - p) * d, eta, mu, y, z1, z2)
    assert siqrs(p, g, eta, d, mu, y, Q, R) == tuple(r[0] * dz[0] + r[1] * dz[1] for r in a)
    assert Q + R == z1 + z2 and d * R == (1 - p) * d * z1 + eta * z2
    det = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    assert det == (eta - (1 - p) * d) / d
print("2. conversion of the report holds, det = (eta-(1-p)*delta)/delta = (d2-eps)/delta: exact")

# 3. singular case eta = (1-p)*delta: D = (1-p)Q - pR obeys D' = -delta*D
for _ in range(N):
    p, (g, d, y, Q, R) = prob(), (rate() for _ in range(5))
    dQ, dR = siqrs(p, g, (1 - p) * d, d, F(0), y, Q, R)
    assert (1 - p) * dQ - p * dR == -d * ((1 - p) * Q - p * R)
print("3. singular case eta = (1-p)*delta: D' = -delta*D: exact")

# 4. second conversion, for eta > (1-p)*delta: Q = p*z1, R = (1-p)*z1 + z2
for _ in range(N):
    p, (g, d, y, z1, z2) = prob(), (rate() for _ in range(5))
    eta = (1 - p) * d + rate()
    dz = two_state(g, eta - (1 - p) * d, (1 - p) * d, d, F(0), y, z1, z2)
    assert siqrs(p, g, eta, d, F(0), y, p * z1, (1 - p) * z1 + z2) == (
        p * dz[0], (1 - p) * dz[0] + dz[1])
    assert d * ((1 - p) * z1 + z2) == (1 - p) * d * z1 + d * z2
print("4. second conversion d1 = eta-(1-p)*delta, eps = (1-p)*delta, d2 = delta: exact")

# 5. Laplace transform of the protection curve of theorem B on the imaginary axis
for _ in range(N):
    d1, e, d2, w = (rate() for _ in range(4))
    a = d1 + e
    # P^(s) = 1/(s+a) + d1/((s+a)(s+d2)), real part at s = i*w
    na, nd = w * w + a * a, w * w + d2 * d2
    re = a / na + d1 * (a * d2 - w * w) / (na * nd)
    assert re == (a * d2 * (d1 + d2) + e * w * w) / (na * nd) and re > 0
print("5. Re P^(i w) = (a*d2*(d1+d2) + eps*w^2)/((w^2+a^2)(w^2+d2^2)) > 0: exact")


# 6. floating point: random irreducible networks, rates differ between cities, W not of rank 1
def simulate(W, g, p, eta, d, state, T, h=0.02):
    n = len(W)

    def rhs(s):
        y, Q, R = s[:n], s[n:2 * n], s[2 * n:]
        dy, dQ, dR = [], [], []
        for i in range(n):
            x = 1 - y[i] - Q[i] - R[i]
            dy.append(x * sum(W[i][j] * y[j] for j in range(n)) - g[i] * y[i])
            a, b = siqrs(p[i], g[i], eta[i], d[i], 0.0, y[i], Q[i], R[i])
            dQ.append(a)
            dR.append(b)
        return dy + dQ + dR

    ever_in_cone = None
    s, t = list(state), 0.0
    while t < T:
        k1 = rhs(s)
        k2 = rhs([u + h / 2 * v for u, v in zip(s, k1)])
        k3 = rhs([u + h / 2 * v for u, v in zip(s, k2)])
        k4 = rhs([u + h * v for u, v in zip(s, k3)])
        s = [u + h / 6 * (a + 2 * b + 2 * c + e) for u, a, b, c, e in zip(s, k1, k2, k3, k4)]
        t += h
        if ever_in_cone is None and min(min(z) for z in stages(s, n, p, eta, d)) > 0:
            ever_in_cone = t
    return s, ever_in_cone


def stages(s, n, p, eta, d):
    """Invert the conversion of the report (needs eta != (1-p)*delta)."""
    out = []
    for i in range(n):
        Q, R = s[n + i], s[2 * n + i]
        det = (eta[i] - (1 - p[i]) * d[i]) / d[i]
        if abs(det) < 1e-12:
            return [(-1.0, -1.0)]
        out.append(((eta[i] / d[i] * Q - (d[i] - eta[i]) / d[i] * R) / det,
                    (p[i] * R - (1 - p[i]) * Q) / det))
    return out


n, worst, entry = 3, 0.0, []
for run in range(6):
    u = random.uniform
    W = [[0.0 if i == j else u(0.5, 3) for j in range(n)] for i in range(n)]
    g = [u(0.5, 1) for _ in range(n)]
    p = [u(0.2, 0.8) for _ in range(n)]
    d = [u(0.2, 0.6) for _ in range(n)]
    eta = [(1 - p[i]) * d[i] * (1 if run >= 4 else u(0.3, 3)) for i in range(n)]  # runs 4, 5: singular
    starts = [[0.01] * n + [0.0] * (2 * n), [0.01] * n + [0.9] * n + [0.0] * n,
              [0.01] * n + [0.0] * n + [0.9] * n]
    ends = [simulate(W, g, p, eta, d, s, 150) for s in starts]
    worst = max(worst, max(abs(a - b) for e in ends[1:] for a, b in zip(e[0], ends[0][0])))
    assert min(ends[0][0][:n]) > 0.01
    if run < 4:
        entry += [e[1] for e in ends]
print("6. floating point, 6 networks, 3 starts each: largest distance between end states %.1e" % worst)
print("   non-singular runs: all stages positive at the latest from t = %.2f" % max(entry))

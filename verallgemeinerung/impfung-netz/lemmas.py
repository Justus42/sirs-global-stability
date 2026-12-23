"""Floating point scan of Lemma 1, Lemma 2 and condition (M) in cases (a), (b), each with a control that must fail."""
import numpy as np
from model import City, draw

rng = np.random.default_rng(1)
h = lambda q: q - 1 - np.log(q)
lo1 = lo2 = 9.0
bad1 = bad2 = 0
for P in np.exp(np.linspace(-7, 9, 65)):
    R = 1 + P
    s = np.r_[np.logspace(-9, 0, 500), 1 + P * np.logspace(-7, 0, 500)]
    s = np.minimum(s, R)
    t = np.r_[np.logspace(-9, 0, 300), 1 + P * np.logspace(-7, -0.001, 300), R - P * np.logspace(-9, -1, 200)]
    S, T = np.meshgrid(s, t)
    size = np.minimum((S - 1) ** 2 + (T - 1) ** 2, 1) + 1e-300
    for f, main in ((1.0, True), (0.5, False)):
        th = -f * (P / R) * np.log((R - T) / P)
        v = P * h(1 / S) + (1 - 1 / S) * (T - 1) - th * (S - T)
        scale = P * h(1 / S) + abs((1 - 1 / S) * (T - 1)) + abs(th * (S - T)) + 1e-300
        if main:
            lo1 = min(lo1, (v / scale)[size > 1e-9].min())
        else:
            bad1 += (v / scale)[size > 1e-9].min() < -1e-6
    S, T = np.meshgrid(s, s)
    for f, main in ((2.0, True), (1.5, False)):
        v = f * P * h(1 / S) + (S - 1) ** 2 / S + (1 - 1 / S) * (T - 1) - (S - 1) ** 2 / (2 * S) + (T - 1) ** 2 / (2 * T)
        scale = (S - 1) ** 2 / S + (T - 1) ** 2 / T + P * h(1 / S) + 1e-300
        q = (v / scale)[scale > 1e-9].min()
        if main:
            lo2 = min(lo2, q)
        else:
            bad2 += q < -1e-6
print("Lemma 1: smallest left side / size %.2e   control (half theta): violated for %d of 65 values of P" % (lo1, bad1))
print("Lemma 2: smallest left side / size %.2e   control (1.5 instead of 2): violated for %d of 65" % (lo2, bad2))

for kind in "ab":
    m = max(((c.cost(), c) for c in (draw(rng, kind, w) for w in (1, 2, 4) for _ in range(700))), key=lambda q: q[0])
    c = m[1]
    print("case (%s): largest sum c_i + 2 int D over 2100 cities: %.5f" % (kind, m[0]),
          "at al, ka, g, nu, de = %.3g %.3g %.3g %.3g %.3g" % (c.al, c.ka, c.g, c.nu, c.de))
# constants of case (b): rho for real and complex poles, and the term with phi
x = np.linspace(1e-6, 1 - 1e-6, 200001)
real = ((1 + x) ** 2 * np.exp(2 * x * x * np.log(x) / (1 - x * x))).max()
for T0 in (np.sqrt(3), 5.0):
    T = np.linspace(T0, 60, 200001)
    eta = np.arctan(1 / T)
    rho = (4 * np.cos(eta) ** 2 * np.exp(-2 * eta / np.tan(2 * eta))).max()
    second = (2 * T * np.exp(-np.pi * T / 2) / (1 - np.exp(-np.pi * T))).max()
    print("case (b), T >= %.3f: rho <= %.4f, term with phi <= %.4f" % (T0, rho, second))
print("case (b), real poles: rho <= %.4f, 4/e = %.4f" % (real, 4 / np.e))
# the corners of (b): smallest nu that is allowed
for name in ("5 de = 6 nu", "de = 2 nu, 50 de <= m"):
    top, n, least = 0, 0, 9e9
    for _ in range(3000):
        ka = rng.choice([0, rng.uniform(0, 1)])
        b = np.sqrt(1 - ka)
        m = (1 + b) ** 2 * (1 + rng.exponential(0.5) * rng.choice([0, 1]))
        # Gamma = 1: al (g - ka) = m b^2, al + g - ka = m - ka
        al = (m - ka) / 2 + rng.choice([-1, 1]) * np.sqrt(max((m - ka) ** 2 / 4 - m * b * b, 0))
        de = rng.uniform(0, 1) * ((m - ka) if name[0] == "5" else m / 50)
        c = City(al, ka, m - al, max(ka, (5 / 6 if name[0] == "5" else 1 / 2) * de * (1 + 1e-12)), de)
        if c.case() == "b":
            top, n = max(top, c.cost()), n + 1
        if c.p[0].imag != 0:
            least = min(least, (c.p[0].real / c.p[0].imag) ** 2 / max(3, c.de, c.m / (2 * c.de)))
    print("case (b), corner %s: largest value %.5f in %d cities, smallest T^2 / max(3, de, m/(2 de)) %.4f" % (name, top, n, least))
out = [c.cost() for c in (draw(rng, None, 3) for _ in range(1500)) if c.case() is None]
print("control, cities outside (a) and (b): %d of %d exceed 1" % (sum(x > 1 + 1e-6 for x in out), len(out)))

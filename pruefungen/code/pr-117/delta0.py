"""Theorem 4 (delta = 0), exact: V' from the original system in rational numbers against the last formula of section 6."""
import random
from fractions import Fraction as F
rnd = random.Random(1); r = lambda z=0: F(0) if rnd.random() < z else F(rnd.randint(1, 60), rnd.randint(1, 20))
n = bad = same = ctrl = 0
while n < 40000:
    al, ka, ga, nu, mu = r(), r(.3), r(.3), r(.3), r()
    bA, bI = r(.2) * 5, r(.2) * 5
    g0, r0, A0 = ga + mu, al + ka + mu, nu + mu
    R0 = (bA + al * bI / g0) * mu / (r0 * A0)
    if R0 <= 1: continue
    xs = r0 / (bA + al * bI / g0); as_ = (mu - A0 * xs) / r0; ys = al * as_ / g0
    assert xs == mu / A0 / R0 and as_ > 0 and xs + as_ + ys <= 1
    q = bI * xs * ys / (r0 * as_)
    x, a, y = (F(rnd.randint(1, 1000), rnd.choice([1000, 10**6])) for _ in range(3))
    if x + a + y > 1: continue
    J = x * (bA * a + bI * y); dx, da, dy = mu - A0 * x - J, J - r0 * a, al * a - g0 * y
    V = (1 - xs / x) * dx + (1 - as_ / a) * da + q * r0 / al * (1 - ys / y) * dy
    s, rho = x / xs, (y / ys) / (a / as_); u = s - 1
    T = -A0 * xs * u * u / s - r0 * as_ * ((1 - q) * u * u / s + q * (1 / s + s * rho + 1 / rho - 3))
    n += 1; same += V == T; bad += V > 0; ctrl += (V - q * r0 / al * (1 - ys / y) * dy) > 0
print(f'{n} rate sets and states: formula exact in {same}, V\' > 0 in {bad}; control without the y term: V\' > 0 in {ctrl}')

"""Two independent ways to compute the same course, without Lean and without numpy.

1. System (6.1) as a delay equation, with Heun's method and the given history on [-h, 0].
2. The model with a response: y' = J - (mu+gamma) y, z' = gamma y - (mu+delta) z, J = (1-y-z) g(F), where F is computed
   from the INTEGRAL F(t) = F0(t) + int_0^t k(t-s) J(s) ds with k(u) = exp(-(mu+gamma)(u-h)) for u >= h, else 0, and
   F0 from the history. So F is never read off from I(t-h).
"""
from math import exp, sin, pi


def endemic(B, mu, beta, alpha, gamma, delta):
    i = (B / mu - (mu + gamma) / beta) / (1 + alpha * (mu + gamma) / beta + gamma / (mu + delta))
    return (mu + gamma) / beta * (1 + alpha * i), i, gamma / (mu + delta) * i


def delay_course(p, S0, hist, R0, T, m):
    B, mu, beta, alpha, gamma, delta, h = p
    dt = h / m
    I = [hist(-h + k * dt) for k in range(m + 1)]  # I[k] is at time (k - m) * dt
    S, R = [S0], [R0]

    def f(s, i, r, id):
        v = beta * s * id / (1 + alpha * id)
        return B - mu * s - v + delta * r, v - (mu + gamma) * i, gamma * i - (mu + delta) * r
    for n in range(round(T / dt)):
        s, i, r = S[-1], I[-1], R[-1]
        a = f(s, i, r, I[n])
        b = f(s + dt * a[0], i + dt * a[1], r + dt * a[2], I[n + 1])
        S.append(s + dt * (a[0] + b[0]) / 2)
        I.append(i + dt * (a[1] + b[1]) / 2)
        R.append(r + dt * (a[2] + b[2]) / 2)
    return S, I[m:], R


def response_course(p, S0, hist, R0, T, m):
    B, mu, beta, alpha, gamma, delta, h = p
    N, a, dt = B / mu, mu + gamma, h / m
    g = lambda x: beta * N * x / (1 + alpha * N * x)
    F0 = lambda k: hist(k * dt - h) / N if k <= m else hist(0.0) / N * exp(-a * (k * dt - h))
    k_ = lambda j: exp(-a * (j * dt - h)) if j >= m else 0.0  # the kernel at age j * dt
    ker = [k_(j) for j in range(round(T / dt) + 2)]
    y, z, J, F = [hist(0.0) / N], [R0 / N], [], []

    def force(n):  # trapezoidal rule on [0, t - h], where the kernel is not zero
        top = n - m
        if top <= 0:
            return F0(n)
        return F0(n) + dt * (sum(ker[n - s] * J[s] for s in range(1, top)) + (ker[n] * J[0] + ker[m] * J[top]) / 2)
    for n in range(round(T / dt)):
        if n == 0:
            F.append(force(0)); J.append((1 - y[0] - z[0]) * g(F[0]))
        F1 = force(n + 1)
        d1 = J[n] - a * y[n], gamma * y[n] - (mu + delta) * z[n]
        yp, zp = y[n] + dt * d1[0], z[n] + dt * d1[1]
        d2 = (1 - yp - zp) * g(F1) - a * yp, gamma * yp - (mu + delta) * zp
        y.append(y[n] + dt * (d1[0] + d2[0]) / 2); z.append(z[n] + dt * (d1[1] + d2[1]) / 2)
        F.append(F1); J.append((1 - y[-1] - z[-1]) * g(F1))
    return [N * (1 - u - v) for u, v in zip(y, z)], [N * u for u in y], [N * v for v in z], [N * x for x in F]


cases = {
    # name: (B, mu, beta, alpha, gamma, delta, h), history, R(0)
    "example of the file, h = 0.1": ((10, .02, .05, .1, .077, .03, .1), lambda t: 150.0, 50.0),
    "the same rates, h = 20, history a wave": ((10, .02, .05, .1, .077, .03, 20.), lambda t: 100 * (1 + sin(2 * pi * t / 7)), 50.0),
    "h = 20, nobody infected at time 0": ((10, .02, .05, .1, .077, .03, 20.), lambda t: max(0., -t - 5), 0.0),
    "R0 = 2.0, h = 40, history above N": ((10, .02, .000388, .001, .077, .001, 40.), lambda t: 100 - 30 * t, 100.0),
}
for name, (p, hist, R0) in cases.items():
    B, mu, beta, alpha, gamma, delta, h = p
    N = B / mu
    S0 = N - hist(0.0) - R0
    print(f"{name}: R0 = {B * beta / (mu * (mu + gamma)):.3f}")
    for m in (20, 40, 80) if h > 1 else (2, 4):
        T = 5 * h if h > 1 else 40
        A, C = delay_course(p, S0, hist, R0, T, m), response_course(p, S0, hist, R0, T, m)
        gap = max(abs(u - v) for q in range(3) for u, v in zip(A[q], C[q]))
        hh = [hist(-h + k * h / m) for k in range(m)] + A[1]
        gapF = max(abs(u - v) for u, v in zip(C[3], hh))
        print(f"   step h/{m}: largest difference in S, I, R {gap:.2e}, of N*F(t) and I(t-h) {gapF:.2e}")
    X = delay_course(p, S0, hist, R0, 6000 if h > 1 else 1500, 80 if h > 1 else 4)
    e = endemic(*p[:6])
    print("   end of a long run: ", *(f"{q[-1]:.4f}" for q in X), " equilibrium:", *(f"{q:.4f}" for q in e))

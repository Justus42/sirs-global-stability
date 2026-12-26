"""Status-based two-strain model: check the Lyapunov identity and the classification.

S_i' = m(1-S_i) + w_i(1-S_i-I_i) - b_i I_i S_i - s_ji b_j I_j S_i,  I_i' = I_i (b_i S_i - g_i - m)
s_ji in [0,1] is the protection that infection with j gives against i; m births = deaths.
"""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp


def identity():
    S1, S2, I1, I2, X1, X2, Y1, Y2 = sp.symbols("S1 S2 I1 I2 X1 X2 Y1 Y2", positive=True)
    b1, b2, w1, w2, s12, s21, m = sp.symbols("b1 b2 w1 w2 s12 s21 m", positive=True)
    # equilibrium (X, Y): eliminate 1-X_i through S_i' = 0. g_i is kept as b_i X_i - m (case Y_i > 0).
    x = sp.Matrix([S1 - X1, S2 - X2])
    rhs = lambda S, I, w, b, s, J, bj: -(m + w) * S - w * I - b * I * S - s * bj * J * S
    dS = sp.Matrix([rhs(S1, I1, w1, b1, s21, I2, b2) - rhs(X1, Y1, w1, b1, s21, Y2, b2),
                    rhs(S2, I2, w2, b2, s12, I1, b1) - rhs(X2, Y2, w2, b2, s12, Y1, b1)])
    B = sp.Matrix([[w1 + b1 * X1, s21 * b2 * X1], [s12 * b1 * X2, w2 + b2 * X2]])
    k1, k2 = s12 * X2, s21 * X1
    P = sp.simplify(sp.diag(k1 * b1, k2 * b2) * B.inv())
    D = sp.diag(m + w1 + b1 * I1 + s21 * b2 * I2, m + w2 + b2 * I2 + s12 * b1 * I1)
    dV = (x.T * P * dS)[0] + k1 * (I1 - Y1) * b1 * x[0] + k2 * (I2 - Y2) * b2 * x[1]
    q = sp.simplify(P[0, 1] ** 2 / (P[0, 0] * P[1, 1]))
    print("P symmetric:", sp.simplify(P - P.T) == sp.zeros(2))
    print("V' = -x^T P D x:", sp.simplify(dV + (x.T * P * D * x)[0]) == 0)
    print("q - s12 s21 b1X1 b2X2/((w1+b1X1)(w2+b2X2)):",
          sp.simplify(q - s12 * s21 * b1 * X1 * b2 * X2 / ((w1 + b1 * X1) * (w2 + b2 * X2))))


def saturated(R1, R2, g, w, s12, s21, m):
    """All equilibria that no absent strain can invade; the theorem says there is exactly one."""
    G = [g[0] + m, g[1] + m]
    b = [R1 * G[0], R2 * G[1]]
    out = []
    if R1 <= 1 and R2 <= 1:
        out.append((1.0, 0.0, 1.0, 0.0))
    i1 = (m + w[0]) * (1 - 1 / R1) / (G[0] + w[0])
    i2 = (m + w[1]) * (1 - 1 / R2) / (G[1] + w[1])
    x2 = (m + w[1]) / (m + w[1] + s12 * b[0] * i1)
    x1 = (m + w[0]) / (m + w[0] + s21 * b[1] * i2)
    if R1 > 1 and R2 * x2 <= 1:
        out.append((1 / R1, i1, x2, 0.0))
    if R2 > 1 and R1 * x1 <= 1:
        out.append((x1, 0.0, 1 / R2, i2))
    M = np.array([[G[0] + w[0], s21 * b[1] / R1], [s12 * b[0] / R2, G[1] + w[1]]])
    y = np.linalg.solve(M, [(m + w[0]) * (1 - 1 / R1), (m + w[1]) * (1 - 1 / R2)])
    if min(y) > 0 and R1 > 1 and R2 > 1:
        out.append((1 / R1, y[0], 1 / R2, y[1]))
    return b, G, out


def jacobian_abscissa(b, g, w, s12, s21, m, e):
    X1, Y1, X2, Y2 = e
    J = np.array([
        [-(m + w[0] + b[0] * Y1 + s21 * b[1] * Y2), -(w[0] + b[0] * X1), 0, -s21 * b[1] * X1],
        [b[0] * Y1, 0, 0, 0],
        [0, -s12 * b[0] * X2, -(m + w[1] + b[1] * Y2 + s12 * b[0] * Y1), -(w[1] + b[1] * X2)],
        [0, 0, b[1] * Y2, 0]])
    return np.linalg.eigvals(J).real.max()


def draw(rng, extreme):
    R1, R2 = 1 + 10 ** rng.uniform(-1.5, 1.3, 2)
    g = (1.0, 10 ** rng.uniform(-1, 1))
    span = (-4, 1) if extreme else (-2, 0)
    w = tuple(10 ** rng.uniform(*span, 2))
    s12, s21 = 1 - 10 ** rng.uniform(-4, 0, 2) if rng.random() < 0.5 else rng.uniform(0, 1, 2)
    return R1, R2, g, w, s12, s21, rng.choice([0.0, 1e-3])


def main():
    identity()
    rng = np.random.default_rng(20261226)
    n, count, coex, worst, outside = 200000, set(), 0, -np.inf, 0
    for _ in range(n):
        R1, R2, g, w, s12, s21, m = draw(rng, True)
        b, G, eqs = saturated(R1, R2, g, w, s12, s21, m)
        count.add(len(eqs))
        if eqs and eqs[-1][1] > 0 and eqs[-1][3] > 0:
            coex += 1
            rho = (m + w[0]) / (m + w[1])
            outside += 4 * rho / (1 + rho) ** 2 < s12 * s21
            scale = min(m + w[0], m + w[1], b[0] * eqs[-1][1], b[1] * eqs[-1][3])
            worst = max(worst, jacobian_abscissa(b, g, w, s12, s21, m, eqs[-1]) / scale)
    print(f"{n} draws: numbers of non-invadable equilibria seen {sorted(count)}")
    print(f"coexistence equilibria {coex}, of these outside condition (W) {outside}, "
          f"largest scaled real part {worst:.3g}")

    prolonged = 0
    done = {"inside (W)": [0, 0], "outside (W)": [0, 0]}
    while min(v[0] for v in done.values()) < 150:
        R1, R2, g, w, s12, s21, m = draw(rng, True)
        rho = (m + w[0]) / (m + w[1])
        key = "inside (W)" if 4 * rho / (1 + rho) ** 2 >= s12 * s21 else "outside (W)"
        if done[key][0] >= 150:
            continue
        b, G, eqs = saturated(R1, R2, g, w, s12, s21, m)
        e = np.array(eqs[0])
        lam = jacobian_abscissa(b, g, w, s12, s21, m, e) if min(e[1], e[3]) > 0 else None
        if lam is None or lam > -1e-5:
            continue  # only coexistence cases that settle within a feasible time

        def f(t, z):
            S1, u, S2, v = z
            I1, I2 = np.exp(min(u, 0.0)), np.exp(min(v, 0.0))  # I_i <= 1 on true solutions; guards trial steps
            return [m * (1 - S1) + w[0] * (1 - S1 - I1) - b[0] * I1 * S1 - s21 * b[1] * I2 * S1, b[0] * S1 - G[0],
                    m * (1 - S2) + w[1] * (1 - S2 - I2) - b[1] * I2 * S2 - s12 * b[0] * I1 * S2, b[1] * S2 - G[1]]
        i0 = 10 ** rng.uniform(-6, -0.5, 2)
        s0 = rng.uniform(0, 1, 2) * (1 - i0)
        start, horizon = [s0[0], np.log(i0[0]), s0[1], np.log(i0[1])], 60 / -lam
        for attempt in range(4):  # a strain can fall to exp(-500) and needs long to grow back
            sol = solve_ivp(f, (0, horizon), start, method="LSODA", rtol=1e-8, atol=1e-10)
            z = sol.y[:, -1]
            err = max(abs(z[0] - e[0]), abs(z[2] - e[2]),
                      abs(np.exp(z[1]) / e[1] - 1), abs(np.exp(z[3]) / e[3] - 1))
            if err < 1e-3:
                break
            horizon *= 4
        prolonged += attempt > 0
        done[key][0] += 1
        arrived = bool(sol.success and err < 1e-3)
        done[key][1] += arrived
        if not arrived:
            print("NOT ARRIVED", key, R1, R2, g, w, s12, s21, m, "start", s0, i0, "lam", lam, "err", err, sol.message)
    print("runs to the coexistence equilibrium [runs, arrived]:", done, "needed a longer run:", prolonged)


if __name__ == "__main__":
    main()

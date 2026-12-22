"""Symbolic check (sympy) of the formulas for V' in SATZ.md, parts A and C (part B is C with WA = 0, kap = 0).

ln s, ln eps_j, ln v_j, ln u are independent symbols, so only algebra and ln(ab) = ln a + ln b is used.
City 0 of n, arbitrary neighbours. What is left over after the claimed terms is sum_j b_ij (p_j) - (own p),
which vanishes after summation over the cities because row and column sums of b agree.
"""
import sympy as sp

h = lambda a, la: a - 1 - la


def part_c(n, wrong=0):
    s, ep, xs, As, Ys, mu, al, kap, ga, c, u = sp.symbols("s eps x_s a_s y_s mu alpha kappa gamma c u", positive=True)
    ls, lu = sp.symbols("ls lu")
    le, lv = sp.symbols(f"le0:{n}"), sp.symbols(f"lv0:{n}")
    e = [ep] + list(sp.symbols(f"e1:{n}", positive=True))
    bA, bI = sp.symbols(f"bA0:{n}", nonnegative=True), sp.symbols(f"bI0:{n}", nonnegative=True)
    q = sp.symbols("q")                                       # q B = column sum of bI (free here)
    zs = 1 - xs - As - Ys                                     # the four shares add up to 1
    v0 = sp.symbols("v", positive=True)
    v = [v0] + list(sp.symbols(f"v1:{n}", positive=True))
    # state shares also add up to 1: solve for u
    uval = (1 - xs * s - As * ep - Ys * v0) / zs
    B = sum(bA) + sum(bI)                                     # = c x* f* = c (al+kap+mu) a*
    # equilibrium equations fix the rates: al a* = (ga+mu) y*, kap a* + ga y* = (de+mu) z*, B = c (al+kap+mu) a*
    al_ = (ga + mu) * Ys / As
    de = (kap * As + ga * Ys) / zs - mu
    cval = B / ((al_ + kap + mu) * As)
    D = cval * de * zs
    p = kap * As / (kap * As + ga * Ys)
    k = As - p * (As + Ys)
    x, a, y, z = xs * s, As * ep, Ys * v0, zs * uval
    xf = s * sum(bA[j] * e[j] + bI[j] * v[j] for j in range(n)) / cval
    dx = mu * (1 - x) + de * z - xf
    da = xf - (al_ + kap + mu) * a
    dy = al_ * a - (ga + mu) * y
    dz = kap * a + ga * y - (de + mu) * z
    U = uval
    left = cval * ((1 - 1 / s) * dx + (1 - 1 / ep) * da) + (q * B + D * k * (1 + wrong)) / ((ga + mu) * Ys) * (1 - 1 / v0) * dy \
        + D * (As + Ys) / ((de + mu) * zs) * (1 - 1 / U) * dz
    rho, tau = ep / v0, v0 / U
    lr, lt = le[0] - lv[0], lv[0] - lu
    R = q * h(rho, lr) + (1 - x) * (h(U / s, lu - ls) + h(1 / U, -lu)) + x * h(1 / s, -ls) - k * (rho - 1) * (tau - 1)
    right = -sum(bA[j] * h(s * e[j] / ep, ls + le[j] - le[0]) + bI[j] * h(s * v[j] / ep, ls + lv[j] - le[0]) for j in range(n)) \
        - mu * cval * (h(1 / s, -ls) + xs * h(s, ls)) - (B - D) * q * h(rho, lr) - D * R
    # leftover: sum_j [bA_j (e_j - le_j) + bI_j (v_j - lv_j)] - [(1-q) B (e_0 - le_0) + q B (v_0 - lv_0)]
    left_over = sum(bA[j] * (e[j] - le[j]) + bI[j] * (v[j] - lv[j]) for j in range(n)) \
        - (1 - q) * B * (e[0] - le[0]) - q * B * (v[0] - lv[0])
    return vanishes(left - right - left_over)


def part_a(n, wrong=0):
    s, xs, Ys, mu, ga, v0 = sp.symbols("s x_s y_s mu gamma v", positive=True)
    ls, lu = sp.symbols("ls lu")
    lv = sp.symbols(f"lv0:{n}")
    v = [v0] + list(sp.symbols(f"v1:{n}", positive=True))
    b = sp.symbols(f"b0:{n}", nonnegative=True)
    zs = 1 - xs - Ys
    U = (1 - xs * s - Ys * v0) / zs
    B = sum(b)
    c = B / ((ga + mu) * Ys)
    de = ga * Ys / zs - mu
    D = c * de * zs
    x, y, z = xs * s, Ys * v0, zs * U
    xf = s * sum(b[j] * v[j] for j in range(n)) / c
    left = c * ((1 - 1 / s) * (mu * (1 - x) + de * z - xf) + (1 - 1 / v0) * (xf - (ga + mu) * y)) \
        + (D * Ys / ((de + mu) * zs) + wrong) * (1 - 1 / U) * (ga * y - (de + mu) * z)
    right = -sum(b[j] * h(s * v[j] / v0, ls + lv[j] - lv[0]) for j in range(n)) - mu * c * (h(1 / s, -ls) + xs * h(s, ls)) \
        - D * ((1 - x) * (h(U / s, lu - ls) + h(1 / U, -lu)) + x * h(1 / s, -ls))
    left_over = sum(b[j] * ((v[j] - lv[j]) - (v0 - lv[0])) for j in range(n))
    return vanishes(left - right - left_over)


def vanishes(expr):
    """Exact: the expression is polynomial of degree 1 in the log symbols, every coefficient must cancel."""
    return sp.cancel(sp.together(expr)) == 0


if __name__ == "__main__":
    for n in (1, 2, 3):
        print(f"{n} cities: A holds {part_a(n)}, control with a wrong weight {part_a(n, 1)}; "
              f"C holds {part_c(n)}, control {part_c(n, 1)}", flush=True)

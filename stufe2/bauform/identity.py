"""Symbolic check of the identities behind SATZ.md (sympy). Logarithms are replaced by independent
symbols ls = ln s, lu = ln u, lv = ln v, so nothing but algebra and ln(ab) = ln a + ln b is used.

For city i with neighbour values v_j, and x + y + z = 1 at the state and at the equilibrium:
  c_i [ (1-x*/x) x' + (1-y*/y) y' + y* ln(z/z*) z' ]
    = - sum_j b_ij h(s v_j/v_i) - B_i [ (1-x) h(u/s) + (1-x*) e(u) + x* e(s) ]
      + sum_j b_ij (p_j - p_i),     p_j = v_j - ln v_j
with b_ij = c_i x_i* W_ij y_j*, B_i = sum_j b_ij, h(a) = a-1-ln a, e(a) = a ln a - a + 1.
The last sum vanishes after summation over i when row and column sums of b agree.
"""
import sympy as sp


def city(n, wrong=0):
    """City i = 0 of n; the identity is the same for every city."""
    s, u, xs, zs, ls, lu, c = sp.symbols("s u x_s z_s ls lu c", positive=True)
    W = sp.symbols(f"W0:{n}", positive=True)
    ys = [1 - xs - zs] + list(sp.symbols(f"Y1:{n}", positive=True))
    x, z = s * xs, u * zs
    y0 = 1 - x - z
    v = [y0 / ys[0]] + list(sp.symbols(f"v1:{n}", positive=True))
    lv = sp.symbols(f"lv0:{n}")
    force = sum(W[j] * v[j] * ys[j] for j in range(n))
    g = xs * sum(W[j] * ys[j] for j in range(n)) / ys[0]
    d = g * ys[0] / zs
    dx, dy, dz = d * z - x * force, x * force - g * y0, g * y0 - d * z
    left = c * ((1 - 1 / s) * dx + (1 - 1 / v[0]) * dy + (ys[0] + wrong) * lu * dz)
    b = [c * xs * W[j] * ys[j] for j in range(n)]
    B = sum(b)
    h = lambda a, la: a - 1 - la
    e = lambda a, la: a * la - a + 1
    right = -sum(b[j] * h(s * v[j] / v[0], ls + lv[j] - lv[0]) for j in range(n)) - B * (
        (1 - x) * h(u / s, lu - ls) + (1 - xs) * e(u, lu) + xs * e(s, ls)) + sum(
        b[j] * ((v[j] - lv[j]) - (v[0] - lv[0])) for j in range(n))
    return sp.simplify(sp.together(left - right))


for n in (1, 2, 3, 4):
    print(n, "cities: left - right =", city(n), "| control with a wrong weight is zero:", city(n, 1) == 0)

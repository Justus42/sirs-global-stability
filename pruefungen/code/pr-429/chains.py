"""Reviewer check of pull request 429 (floating point, a hint and not a proof): every link of the estimates in
SATZ.md, sections 3 to 5, on pairs of points that lie on one curve. Sampling differs from the author's:
theta, k, the earlier point and omega are drawn, m follows. A link is 'left >= right' with a relative tolerance."""
import numpy as np
np.seterr(all='ignore'); rng = np.random.default_rng(429); N = 4_000_000; TOL = 1e-8; ln = np.log
lu = lambda lo, hi: 10 ** rng.uniform(lo, hi, N)
def pick(*v): return np.choose(rng.integers(len(v), size=N), v)
def link(name, hyp, left, right):
    h = hyp & np.isfinite(left) & np.isfinite(right); d = ((left - right) / (1e-300 + np.abs(left) + np.abs(right) + 1))[h]
    print(f"  {name:46s} points {h.sum():8d}  violated {(d < -TOL).sum():6d}  min {d.min() if d.size else float('nan'):.1e}")
M = lambda r: np.where(np.abs(r - 1) < 1e-6, 1 + (r - 1) / 2, r * ln(r) / (r - 1))

print('N(b, xi, r) of Lemma B')
xi = 1 + lu(-4, 4); r = xi * (1 + lu(-4, 4))
for nm, b in (('b <= 1', pick(rng.random(N), 1 - lu(-5, 0))), ('b >= M(xi)', M(xi) * (1 + lu(-5, 4)))):
    link(nm, b > 0, b * b * r / xi + M(xi), b * (1 + M(r)))
b = 1 + rng.random(N) * (M(xi) - 1); link('control 1 < b < M(xi), must fail', b > 0, b * b * r / xi + M(xi), b * (1 + M(r)))

def pairs(k):
    th = pick(rng.random(N), lu(-4, 0), 1 - lu(-4, 0)); et = 1 - th
    b2 = np.exp(pick(-1., 1.) * lu(-3, .8)); a2 = np.exp(pick(-1., 1.) * lu(-3, 1.))
    om = pick(rng.random(N), 1 - lu(-5, 0), lu(-5, 0), 1 + lu(-3, 2)); q = (a2 - 1) + k * et / th * (b2 - 1); m = (1 - om) / q
    y = np.exp(-pick(lu(-4, 1), lu(-4, 1) / k)); b1, a1 = y * b2, y ** k * a2
    w1 = 1 - m * ((a1 - 1) + k * et / th * (b1 - 1))
    return th, et, a1, b1, w1, a2, b2, om, y, (m > 0) & (a1 > 1e-250)
def run(k, full):
    th, et, a1, b1, w1, a2, b2, om, y, ok = pairs(k)
    X1, X2, t1, t2 = th * a1 + et * b1, th * a2 + et * b2, b1 / a1, b2 / a2; La = ln(X2)
    s1, s2 = t1 * X1 - w1, t2 * X2 - om
    z = lambda a, b, w, X, t, s: b * (t - w + ln(X)) / s                       # zero of phi in beta
    z1, z2 = z(a1, b1, w1, X1, t1, s1), z(a2, b2, om, X2, t2, s2)
    link('l(later) <= u(earlier)', ok & (s1 < 0) & (s2 > 0), z2, z1); link('l(earlier) <= u(later)', ok & (s1 > 0) & (s2 < 0), z1, z2)
    if not full: return
    u = z2; bs = b2 * (b2 / X2 + La - om) / (b2 - om); W = 1 + (1 - om) * (1 - X1) / (X2 - 1); D = u - bs; gap = b1 / X1 - t1
    A1 = ok & (s2 < 0) & (s1 > 0) & (b1 < 1) & (w1 < 1) & (X1 > 1); print('  A1 points:', A1.sum())
    A2 = ok & (s2 > 0) & (s1 < 0) & (b2 < 1) & (om < 1) & (X2 > 1) & (X1 < 1) & (w1 >= 1)
    print(' A2'); link('(4) w1 >= W', A2, w1, W); link('(6)', A2, bs - b2 / X2, La)
    link('(7)', A2, D, et * (a2 - b2) * La / (X2 - om))
    H = A2 & (a1 > b1) & (u < np.minimum(1, b1 / X1))
    L0, L1 = (W - b1) * D, et * (a2 - b2) * La * (1 - X1) / (X2 - 1)
    R1, R0 = et * (a2 - b2) * (b1 / X1 * (y - X1 / X2) - y * La), et * (a1 - b1) * b1 * (b1 - u * X1) / (a1 * X1)
    sc = et * (a2 - b2)                                                       # scale-free form of the links
    link('(9) left >= its bound', H, L0 / sc, L1 / sc); link('(9) bound >= bound', H, L1 / sc, R1 / sc); link('(9) bound >= right', H, R1 / sc, R0 / sc)
    B2 = ok & (s2 > 0) & (s1 < 0) & (b1 > 1) & (w1 > 1) & (X1 < 1) & (X2 > 1) & (om <= 1) & (t2 * (X2 - 1) > La) & (u < b1)
    print(' B2 with u < b1'); link('W >= w1', B2, W, w1); link('W >= b1', B2, W, b1); link('b2 >= M(X2)', B2, b2, M(X2))
    G = W * (bs / b1 - 1) + b1 / X1 - bs + ln(X1); link("G(beta*, b1) >= 0", B2, G, 0 * G)
    H = B2 & (t2 > 1); sc = et * t2 * (b2 - a2) * (1 - X1); mid = 1 / X2
    link('(10) left >= bound', H, -gap * (b1 - u * X1) / sc, mid); link('(10) bound >= right', H, mid, -(W - b1) * D / sc)
print('pairs, k > 1'); run(1 + pick(lu(-3, 0), lu(0, 3)), True)
print('control k < 1 (sigma > 1), must fail'); run(lu(-2, -.05), False)

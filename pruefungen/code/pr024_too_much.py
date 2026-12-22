"""Does the argument prove too much? One city with K immune stages S -> I -> R1 -> ... -> RK -> S.
For K = 1 it is the model of the claim. For larger K oscillations are known, so the argument must fail."""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

lam = sp.Symbol("lam")


def model(K, w, g, d):
    """Rates: infection w, recovery g, every stage left at rate d. State (y, z1..zK)."""
    s = sp.symbols(f"y z1:{K + 1}")
    y, z = s[0], s[1:]
    x = 1 - sum(s)
    F = [w * x * y - g * y] + [(g * y if k == 0 else d * z[k - 1]) - d * z[k] for k in range(K)]
    xs = sp.Rational(g) / w
    ys = (1 - xs) / (1 + sp.Rational(g) / d * K)
    e = [ys] + [sp.Rational(g) / d * ys] * K
    assert all(f.subs(dict(zip(s, e))) == 0 for f in F)
    return s, F, xs, e


def hurwitz(K, w, g, d):
    s, F, xs, e = model(K, w, g, d)
    p = sp.Matrix(F).jacobian(s).subs(dict(zip(s, e))).charpoly(lam).all_coeffs()
    n = len(p) - 1
    H = sp.Matrix(n, n, lambda i, j: p[2 * j - i + 1] if 0 <= 2 * j - i + 1 <= n else 0)
    minors = [H[:k, :k].det() for k in range(1, n + 1)]
    return all(q > 0 for q in p), [sp.sign(m) for m in minors], [complex(r) for r in sp.Poly(p, lam).nroots()]


R = sp.Rational
CASES = {1: (R(21, 20), R(3, 1000)), 2: (R(21, 20), R(3, 1000)), 3: (R(21, 20), R(3, 1000)),
         4: (R(5, 4), R(3, 100)), 6: (R(7, 5), R(3, 25)), 10: (R(9, 5), R(3, 8))}
for K, (w, d) in CASES.items():
    pos, signs, roots = hurwitz(K, w, 1, d)
    print(f"K={K}: Hurwitz minors have signs {[int(q) for q in signs]} (exact), largest real part "
          f"{max(r.real for r in roots):+.4f}")

K, g = 10, 1
w, d = CASES[K]
s, F, xs, e = model(K, w, g, d)
f = sp.lambdify(s, F)
e = [float(q) for q in e]
r = solve_ivp(lambda t, u: f(*u), (0, 4000), np.array(e) + np.array([.01 * e[0]] + [0] * K), rtol=1e-10, atol=1e-13,
              t_eval=np.linspace(3000, 4000, 20001))
print(f"K={K}: y* = {e[0]:.4f}, late y between {r.y[0].min():.2e} and {r.y[0].max():.4f}, "
      f"in the last tenth between {r.y[0][-2000:].min():.2e} and {r.y[0][-2000:].max():.4f}")

# the same V, one entropy term per stage, along that cycle
x = 1 - r.y.sum(0)
xs, ys = float(xs), e[0]
D = np.array(f(*r.y))
dV = (1 - xs / x) * -D.sum(0) + (1 - ys / r.y[0]) * D[0]
step1 = dV.copy()
for k in range(1, K + 1):
    dV = dV + ys * np.log(r.y[k] / e[k]) * D[k]
s_, v = x / xs, r.y[0] / ys
u = r.y[1:] / np.array(e[1:])[:, None]
B = float(g) * ys
h = lambda a: a - 1 - np.log(a)
print("step 1 with z = last stage still holds, largest error:",
      np.abs(step1 + B * (h(s_) + np.log(s_) - u[-1] * (1 - 1 / s_))).max())
one = -float(g) * (xs * (s_ - 1) + (1 - xs) * (u[-1] - 1))
print("step 2 (z' as a function of x and z alone) fails, largest error:", np.abs(one - D[K]).max())
print(f"V' > 0 at {np.mean(dV > 0):.0%} of the points of the cycle, maximum {dV.max():.3e}")

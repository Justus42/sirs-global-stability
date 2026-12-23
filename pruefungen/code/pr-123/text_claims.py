"""Statements in the text around the theorem.  Exact where marked, otherwise a linear program for the best certificate in (M)."""
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from certificate_rows import row, old


def best(al, ka, ga, nu, de, mu=0.0, n=900, np_=40):
    """smallest c + 2 d over C on 40 rates p_i and D on a time grid; discretisation error a few 1e-3"""
    k_, g, nn = ka + mu, ga + mu, nu + mu
    m, Gam = al + g, g * (al + k_) / (al + g)
    H, D1, D0 = Gam * (nn + de) / (Gam + de), m + k_ + de, m * (Gam + de)
    rt = np.sqrt(complex(D1**2 / 4 - D0))
    p, co = [D1 / 2 - rt, D1 / 2 + rt], al * (g - k_)
    c = [((nn - k_) * (m - p[0]) - co) / (p[1] - p[0]), ((nn - k_) * (m - p[1]) - co) / (p[0] - p[1])]
    slow, fast = p[0].real, max(abs(p[1]), m)
    t = np.r_[0, np.geomspace(1e-4 / fast, 25 / slow, n)]
    w = np.gradient(t)
    K = sum(ci * np.exp(-pi * t) for ci, pi in zip(c, p)).real
    ps = np.geomspace(slow / 5, 3 * fast, np_)
    s = linprog(np.r_[np.ones(np_), 2 * w], A_ub=-np.c_[ps * np.exp(-np.outer(t, ps)), np.eye(len(t))], b_ub=de * K / H, method="highs")
    return s.fun if s.status == 0 else np.inf


# 1. section 10, item 2: "(a) and the old condition fail => immunity short compared to the infection, vaccination slow"
r = (F(10), F(100), F(1), F(1), F(12, 100), F(0))
al, ka, ga, nu, de, mu = r
Gam = (ga + mu) * (al + ka + mu) / (al + ga + mu)
print("item 2, exact: al, ka, ga, nu, de = 10, 100, 1, 1, 0.12:  row (a) %s, (b) %s, old %s" % (*row(*r), old(*r)))
print("   mean immunity %.2f, mean infection 1/Gamma = %.2f, ratio %.0f;  vaccination %.1f times as fast as loss of immunity"
      % (1 / de, 1 / Gam, Gam / de, nu / de))
print("   best c + 2 d in (M): %.3f" % best(*map(float, r)))
# 2. medical example: is "every 5 years" also outside (M)?
for years in (2, 2.5, 3, 5):
    print("latent 5 d, infectious 7 d, immunity 1 y, vaccination every %.1f y: best c + 2 d = %.3f" % (years, best(1 / 5, 0, 1 / 7, 1 / 365 / years, 1 / 365)))
# 3. smallest nu/de for long immunity, kappa = 0
for q in (1, 10):
    lo, hi = 0.01, 1.0
    for _ in range(12):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if best(float(q), 0, 1.0, mid * 1e-3, 1e-3) <= 1 else (mid, hi)
    print("alpha = %d gamma, de = gamma/1000: (M) reachable down to nu = %.3f de" % (q, hi))
# 4. "only required: vaccination at least half as fast": the condition ka + de <= al + ga is not implied by 50 de <= al + ga + mu
r = (F(1, 100), F(99, 100), F(1), F(1), F(2, 100) + F(1, 10000), F(0))
al, ka, ga, nu, de, mu = r
print("al, ka, ga, nu, de = 0.01, 0.99, 1, 1, 0.0201: 50 de <= al + ga: %s, de <= 2 nu: %s, ka + de <= al + ga: %s, row (b): %s, old: %s"
      % (50 * de <= al + ga + mu, de <= 2 * nu, ka + de <= al + ga, row(*r)[1], old(*r)))

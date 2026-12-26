"""Rigorous (ball arithmetic) evaluation of Psi in Theorem 1 for one explicit P: A = 200, w = 1/5, b/eta = 1/63.
Psi < 0 means (*) fails for sharp pulses.  Re P^ >= 0 is Lemma 1 (by hand); the grid check below is floating point only."""
from flint import arb, acb, ctx, fmpq
import numpy as np
ctx.prec = 100; q = lambda a, b=1: arb(fmpq(a, b))
A, w, k = q(200), q(1, 5), q(63); d = 1 / (1 + A * w); pi = arb.pi()
ex = lambda t: d * (1 - (-pi * t).exp()) / (1 - (-2 * pi).exp())
C = [(0, q(4, 5), lambda t: ex(t)), (q(4, 5), 1, lambda t: ex(t) + (1 - d) * (1 + (t - 1) / w)**2 / 2),
     (1, q(6, 5), lambda t: ex(t) + (1 - d) * (1 - (1 - (t - 1) / w)**2 / 2)), (q(6, 5), 2, lambda t: ex(t) + 1 - d)]
I = sum((acb.integral(lambda t, an: (1 / k + f(t)).log(analytic=an), a, b).real for a, b, f in C), arb(0))
# S = eta (1/k + C):  a/b = 1+k, (a-b) = eta.  Psi = ln ln(1+k) + (1/2) int ln(1/k + C)
print("Psi =", ((1 + k).log().log() + I / 2).str(12))
w_, A_ = .2, 200.; d_ = 1 / (1 + A_ * w_); x = np.concatenate([np.pi * np.arange(1, 4000) + s for s in np.linspace(0, np.pi, 801)])
import math
odd = .5 * np.arctan2(2 * math.tanh(A_) * np.sin(x), 0.) / A_
print("grid minimum of E sin(om zeta) for om >= pi: %.2e" % ((1 - d_) * odd * np.sinc(x * w_ / 2 / np.pi)**2 + d_ * np.pi * x / (np.pi**2 + x**2)).min())
# direct check of the closed form for a small A by summing the law of N
A_ = 2.; n = np.arange(1, 4001, 2); p = math.tanh(A_)**n / (n * A_); om = np.linspace(.1, 20, 50)
print("law of N: total %.12f, mean %.6f = sinh(2A)/2A %.6f, sine formula error %.1e" % (p.sum(), (n * p).sum(), math.sinh(2 * A_) / 2 / A_,
      abs((p * np.sin(np.outer(om, n))).sum(1) - .5 * np.arctan(2 * math.tanh(A_) * np.sin(om) * math.cosh(A_)**2) / A_).max()))

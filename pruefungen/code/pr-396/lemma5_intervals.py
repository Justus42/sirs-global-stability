"""Independent check of Lemma 5 in verallgemeinerung/schutzverlauf-mischungen/SATZ.md (pull request 396).

Rigorous: ball arithmetic (Arb via python-flint), no floating point decision. Does not use lemma_check.py, its
polynomial, its Bernstein coefficients or Bernstein's inequality; the logarithms are enclosed directly.

Claim: P(d,x) = (1-d+x) b(1-d) + (1-d) X b(1+x/X) - x d (1 - (1+x/X)/Lam) > 0 for 0 < x <= d < 1, b(w) = w ln w - w + 1.
With x = f d and
    A(d) = b(1-d)/d^2 = int_0^1 (1-t)/(1-d t) dt   (increasing in d, A(0) = 1/2, A(1) = 1),
    B(r) = b(1+r)/r^2 = int_0^1 (1-t)/(1+r t) dt   (decreasing in r, B(0) = 1/2)
    P/d^2 = (1-d+f d) A(d) + (1-d) f^2/X B(f d/X) - f (1 - (1+f d/X)/Lam) =: H(d,f).
On a box [d0,d1] x [f0,f1] monotonicity gives the lower bound
    H >= (1-d1+f0 d1) A(d0) + (1-d1) f0^2/X B(f1 d1/X) - f1 (1 - (1+f0 d0/X)/Lam)
(1-d+fd = 1-d(1-f) is decreasing in d and increasing in f).  The unit square is subdivided until every box is positive.
Only the corner d=1, f=0 has H=0 (there 1-d+fd = 0).  Near it, with s = 1-d:  P >= x [ s ln s + d/Lam ] + s b(s), because
b(s) - d = s ln s.  So P > 0 whenever 0 < s <= s0 with s0 |ln s0| < (1-s0)/Lam, s0 < 1/e; the strip d >= 1-s0 is done that way.
"""
import sys
from flint import arb, fmpq, ctx
ctx.prec = 128
Q = fmpq
def A(d):                                   # lower bound for A at rational d in [0,1)
    if d < Q(1, 1000): return arb(Q(1, 2)) + arb(d) / 6
    s = 1 - arb(d); return (s * s.log() + arb(d)) / arb(d) ** 2
def B(r):                                   # lower bound for B at rational r >= 0  (1/(1+rt) >= 1-rt)
    if r < Q(1, 1000): return arb(Q(1, 2)) - arb(r) / 6
    w = 1 + arb(r); return (w * w.log() - arb(r)) / arb(r) ** 2
def positive(box, X, L):
    d0, d1, f0, f1 = box
    v = arb(1 - d1 + f0 * d1) * A(d0) + arb((1 - d1) * f0 ** 2 / X) * B(f1 * d1 / X) - arb(f1 * (1 - (1 + f0 * d0 / X) / L))
    return bool(v > 0), v
def value(d, f, X, L):                      # ball around H at one point
    return arb(1 - d + f * d) * A(d) + arb((1 - d) * f ** 2 / X) * B(f * d / X) - arb(f * (1 - (1 + f * d / X) / L))
def prove(X, L, limit=400000):
    k = 1
    while True:                             # s0 = 2^-k
        s0 = Q(1, 2 ** k); a = arb(s0)
        if k >= 2 and bool(-a * a.log() < (1 - a) / arb(L)): break
        k += 1
    todo = [(Q(0), 1 - s0, Q(0), Q(1))]; n = 0; smallest = Q(1)
    while todo:
        d0, d1, f0, f1 = bx = todo.pop(); n += 1
        if positive(bx, X, L)[0]: smallest = min(smallest, d1 - d0, f1 - f0); continue
        dm, fm = (d0 + d1) / 2, (f0 + f1) / 2
        if dm >= Q(1, 1000) and fm * dm / X >= Q(1, 1000) and bool(value(dm, fm, X, L) < 0):
            return 'FALSE: P < 0 at d = %.5f, x/d = %.5f' % (float(dm.p) / float(dm.q), float(fm.p) / float(fm.q))
        if n > limit: return 'undecided after %d boxes near d = %.5f, x/d = %.5f' % (n, float(dm.p) / float(dm.q), float(fm.p) / float(fm.q))
        if d1 - d0 >= f1 - f0: todo += [(d0, dm, f0, f1), (dm, d1, f0, f1)]
        else: todo += [(d0, d1, f0, fm), (d0, d1, fm, f1)]
    return 'proved, %d boxes, smallest side %s, strip 1-d <= %s by hand estimate' % (n, smallest, s0)
if __name__ == '__main__':
    for X, L, larger in ((Q(1), Q(8), (Q(17, 2), Q(9), Q(10))), (Q(1, 2), Q(20), (Q(22), Q(25), Q(30))), (Q(1, 4), Q(50), (Q(60), Q(75), Q(100)))):
        print('R0 <= %s, Lambda = %s: %s' % (1 + X, L, prove(X, L)), flush=True)
        for l in larger: print('    larger Lambda = %s: %s' % (l, prove(X, l)), flush=True)

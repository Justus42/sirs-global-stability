"""Independent check of Lemma 5 and Lemma 6 in verallgemeinerung/schutzverlauf-mischungen/SATZ.md (pull request 400).

Rigorous: ball arithmetic (Arb via python-flint), corners of all boxes are exact fractions. Does not use lemma_check.py, its
polynomials, Bernstein coefficients or series bounds; exp and log are enclosed directly.

Lemma 5: P(d,x) = (1-d+x) b(1-d) + (1-d) x^2/X - x d (1 - (1+x/X)/Lam) > 0 for 0 < x <= d < 1, b(w) = w ln w - w + 1.
  With x = f d and A(d) = b(1-d)/d^2 = int_0^1 (1-t)/(1-d t) dt (increasing, A(0) = 1/2):
    P/d^2 = (1-d+f d) A(d) + (1-d) f^2/X - f (1 - (1+f d/X)/Lam).
  Lower bound on [d0,d1] x [f0,f1]: (1-d1+f0 d1) A(d0) + (1-d1) f0^2/X - f1 (1 - (1+f0 d0/X)/Lam).
  The only zero is the corner d=1, f=0. With s = 1-d, b(s) - d = s ln s, hence P >= x (s ln s + d/Lam) + s b(s) > 0 whenever
  0 < s <= s0 < 1/e and s0 |ln s0| < (1-s0)/Lam. This strip is done by hand, the program checks the condition on s0.

Lemma 6: g(q,k) = k(1-exp(-q/(k(1+q))))/q + (1-k)^2/(2-kq) - C(q) > 0 for 0 < q <= 2, 0 < k <= 1,
  C(q) = (q-ln(1+q))/q^2 = int_0^1 t/(1+q t) dt (decreasing, C(0) = 1/2).
  The first term increases in k (k(1-exp(-a/k)) does) and decreases in q ((1-e^-E)/E times 1/(1+q), E increasing in q).
  Lower bound on [q0,q1] x [k0,k1]: first term at (q1,k0) [0 if k0 = 0] + (1-k1)^2/(2-k0 q0) - C(q0).
  The only zero is the corner q=0, k=0. For 0 < q <= 1/4, 0 < k <= 1/8 by hand: (1-k)^2/(2-kq) >= 1/2 - k and
  C(q) <= 1/2 - q/3 + q^2/4. If k <= q/4: g >= q/12 - q^2/4 > 0. If k > q/4: E < 4, first term >= (1-e^-4)/(4(1+q)) > 0.19 > k.
Controls: larger Lam, and Lemma 6 with a larger number instead of 2 in the second denominator: a point with negative value is proved.
"""
from collections import deque
from flint import arb, fmpq, ctx
ctx.prec = 128
Q = fmpq
def A(d):
    if d == 0: return arb(1) / 2
    s = 1 - arb(d); return (s * s.log() + arb(d)) / arb(d) ** 2
def C(q):
    if q == 0: return arb(1) / 2
    return (arb(q) - (1 + arb(q)).log()) / arb(q) ** 2
def low5(d0, d1, f0, f1, X, L):
    return arb(1 - d1 + f0 * d1) * A(d0) + arb((1 - d1) * f0 ** 2 / X - f1 * (1 - (1 + f0 * d0 / X) / L))
def first(q, k):
    if k == 0: return arb(0)
    if q == 0: return arb(1)
    return arb(k / q) * (1 - (-arb(q / (k * (1 + q)))).exp())
def low6(q0, q1, k0, k1, X):
    return first(q1, k0) + arb((1 - k1) ** 2 / (X - k0 * q0)) - C(q0)
def prove(low, value, boxes, args, cap=400000):
    """adaptive bisection; returns a proof (number of boxes), a rigorous negative point, or 'undecided'"""
    todo = deque(boxes); n = 0
    while todo:
        a0, a1, b0, b1 = box = todo.popleft(); n += 1
        if low(*box, *args) > 0: continue
        am, bm = (a0 + a1) / 2, (b0 + b1) / 2
        w = value(am, bm, *args)
        if w < 0: return 'FALSE, negative at (%.5f, %.5f)' % (int(am.p) / int(am.q), int(bm.p) / int(bm.q))
        if n > cap: return 'undecided after %d boxes near (%.5f, %.5f)' % (n, int(am.p) / int(am.q), int(bm.p) / int(bm.q))
        todo += [(x0, x1, y0, y1) for x0, x1 in ((a0, am), (am, a1)) for y0, y1 in ((b0, bm), (bm, b1))]
    return 'proved, %d boxes' % n
def val5(d, f, X, L): return low5(d, d, f, f, X, L)
def val6(q, k, X): return low6(q, q, k, k, X)
def lemma5(X, L):
    m = 2
    while True:                                         # widest strip 1-d <= 2^-m that the hand estimate allows
        s0 = arb(Q(1, 2 ** m))
        if s0 * -s0.log() < (1 - s0) / arb(L): break
        m += 1
    top = 1 - Q(1, 2 ** m)
    return prove(low5, val5, [(Q(0), top, Q(0), Q(1))], (X, L)) + ', strip 1-d <= 1/%d by hand' % 2 ** m
def lemma6(X):
    start = [(Q(1, 4), X, Q(0), Q(1)), (Q(0), Q(1, 4), Q(1, 8), Q(1))]
    return prove(low6, val6, start, (X,)) + ', corner [0,1/4] x [0,1/8] by hand'
if __name__ == '__main__':
    for X, L, more in ((Q(2), Q(8), (Q(17, 2), Q(9))), (Q(1), Q(20), (Q(23), Q(26))), (Q(1, 2), Q(80), (Q(90),)), (Q(1, 4), Q(300), (Q(350), Q(400)))):
        print('Lemma 5, R0 <= %s, Lambda = %s: %s' % (1 + X, L, lemma5(X, L)), flush=True)
        for M in more: print('    Lambda = %s: %s' % (M, lemma5(X, M)), flush=True)
    print('Lemma 6 (q <= 2): ' + lemma6(Q(2)))
    for X in (Q(21, 10), Q(4)):
        print('    control, 2 replaced by %s: %s' % (X, prove(low6, val6, [(Q(0), Q(1, 4), Q(0), Q(1, 8))], (X,))))

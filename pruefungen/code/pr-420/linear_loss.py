"""Reviewer check of pull request 420, Folgerung 5: fully protected for an Exp(c) time, then gamma(a) = min(a,1).
Ball arithmetic (Arb).  Condition (8) of schutzverlauf-klasse: |G^(iw)| >= F |K^(iw)|.  Own formula for K^: one integral
over the infection age v, inner integral in closed form.  Also R0 = F (1/c + int exp(-F Gamma)) at the same point."""
from flint import acb, arb, ctx, fmpq

ctx.prec = 120
q = lambda p, r=1: arb(fmpq(p, r))


def point(c, F, w):
    i = acb(0, w)
    surv = lambda v: (-F * v * v / 2).exp()
    h = lambda v: v / i - (1 - (-i * v).exp()) / (i * i)          # int_0^v a exp(-iw(v-a)) da, v <= 1
    tail = (-F / 2).exp()
    g = acb.integral(lambda v, _: surv(v) * (-i * v).exp(), 0, 1) + tail * (-i).exp() / (F + i)
    K = acb.integral(lambda v, _: surv(v) * h(v), 0, 1)
    K += tail * (h(acb(1)) / (F + i) + (1 / F - 1 / (F + i)) / i)
    G = (1 + c * g) / (c + i)
    mean = acb.integral(lambda v, _: surv(v), 0, 1).real + tail / F
    return abs(G) / (F * abs(K)) - 1, F * (1 / c + mean)


if __name__ == '__main__':
    print("rigorous: |G|/(F|K|) - 1 < 0 means |g(iw)| > 1, unstable for a suitable infectivity")
    for c, F, w in ((q(1), q(3, 10), q(181, 40)), (q(1), q(1), q(53, 10)), (q(1), q(2), q(57, 10)), (q(30), q(1, 200), q(61, 10)), (q(1, 5), q(1, 20), q(21, 5))):
        m, R0 = point(c, F, w)
        print(f"  c={float(c):g} F={float(F):g} w={float(w):g}: {m.str(8)}  negative: {bool(m < 0)}  R0 = {R0.str(8)}")
    ctx.prec = 64
    print("floating scan: largest R0 on the grid with a violation")
    for c in (q(1, 5), q(1), q(5), q(30)):
        best = (0,)
        for j in range(60):
            F = q(1, 100) * (q(j, 10)).exp()
            v = min((float(point(c, F.mid(), q(200 + 5 * k, 50))[0]), 4 + .1 * k) for k in range(0, 90))
            if v[0] < -1e-7:
                R0 = float(point(c, F.mid(), q(5))[1]); best = max(best, (R0, float(F), *v))
        print(f"  c={float(c):g}: R0, F, margin, w =", *["%.4g" % x for x in best])

"""Certified violation of (*) by the lattice-type protection curve (period 2, one sharp pulse per period).
zeta = n + w*Triangle(-1,1), n odd with weight q^n/n, with prob. 1-d ; zeta ~ Exp(pi) with prob. d ; A = artanh q, d = 1/(1+A w).
S just after a pulse of size m is m(s+F(t)), F = distribution function of (zeta mod 2), s > 0 free (m = 1/(s+sum_k P(2k))).
Psi = <ln S> + ln<J/S> - ln<J> = <ln(s+F)> + ln ln(1+1/s).  (*) says Psi >= 0.  Ball arithmetic (Arb), every printed bound is rigorous."""
from flint import arb, acb, ctx, fmpq
ctx.prec = 100


def F(t, A, w, piece):
    d = 1/(1+A*w); e = (1-(-acb.pi()*t).exp())/(1-(-2*acb.pi()).exp())
    y = (t-1)/w; G = {0: acb(0), 1: (1+y)**2/2, 2: 1-(1-y)**2/2, 3: acb(1)}[piece]
    return (1-d)*G+d*e


def psi(A, w, s):
    A, w, s = acb(A), acb(fmpq(*w)), acb(fmpq(*s)); cut = [acb(0), 1-w, acb(1), 1+w, acb(2)]
    I = sum(acb.integral(lambda t, a, p=p: (s+F(t, A, w, p)).log(analytic=a), cut[p], cut[p+1]) for p in range(4))
    return (I/2+(1+1/s).log().log()).real


if __name__ == '__main__':
    for A, w, s in [(10, (3, 10), (1, 10)), (40, (3, 5), (1, 10)), (60, (9, 25), (9, 100)), (100, (1, 3), (1, 25)), (1000, (1, 5), (1, 500))]:
        v = psi(A, w, s); print(f'A={A} w={w[0]}/{w[1]} s={s[0]}/{s[1]}  Psi =', v.str(12), ' certified negative:', bool(v < 0))

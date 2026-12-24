"""Balanced traffic, infection only at home, three cities: immunity of 3000 and 2500 infection periods is enough.

Found by continuation from E3 with a local optimiser (floating point), then rounded to fractions and checked here with
the same exact routine as E1 to E4. City 2 has a tiny own transmission rate; N is given, so balance is exact.
"""
from fractions import Fraction as Q
from examples_exact import check, I
def line(N, F1, F2):
    N = [Q(v) for v in N]; a, b, c, e = Q(F1)/N[0], Q(F1)/N[1], Q(F2)/N[1], Q(F2)/N[2]; o = Q(0)
    return [[-a, a, o], [b, -b - c, c], [o, e, -e]]
if __name__ == '__main__':
    check('B3000', line(['0.713', '0.286', '0.0009'], '0.00345', '0.0032'), Q(1, 3000), [Q('4.7e-6'), Q('1.45e-6'), Q('1.25e-4')], I(3), 2)
    check('B2500', line(['0.715', '0.284', '0.0012'], '0.00415', '0.004'), Q(1, 2500), [Q('7.6e-6'), Q('2.42e-6'), Q('1.67e-4')], I(3), 2)

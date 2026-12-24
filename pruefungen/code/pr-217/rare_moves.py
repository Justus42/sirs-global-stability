"""E1b with rarer moves: stay of 5 immunity periods (E1b: 0.8). Same exact routine as for E1 to E4."""
from fractions import Fraction as Q
from examples_exact import check
m = Q(1, 2500)
check('E1c', [[-m, m], [m, -m]], Q(1, 500), [Q(13, 10**6), Q(528, 10**6)], [[Q(99, 100), Q(1, 100)]]*2, 2)

"""Floating point: proportionate mixing with contact numbers by age, b = h = c(a).
The numbers are recalled from Mossong et al. 2008 (POLYMOD), Table 1, NOT checked against the table;
the shape (rise in children, peak at 10-19, plateau, fall after 50) is confirmed by the article's text."""
import numpy as np
from steps import EXAMPLES, example, r0, unstable_count

c = np.array([10.21, 14.81, 18.22, 17.58, 13.57, 14.14, 13.83, 12.30, 9.21, 6.89]) / 13.4
d = [5] * 4 + [10] * 6
n = len(d)
print("control, must be 2 (a complex pair):", *(unstable_count(*example(e)) for e in EXAMPLES))
print("years of immunity, days infected, R0, number of unstable eigenvalues")
for T in (50, 10, 2, 1):
    for days in (7, 14):
        for J in (.25, 1., 3.):
            a = (d, J / T * c, [365 / days] * n, [1 / T] * n, c)
            k, fine = unstable_count(*a)
            print(f"{T:4d} {days:4d}   {r0(*a):.2f}   {k}   {'ok' if fine else 'GRID TOO COARSE'}", flush=True)

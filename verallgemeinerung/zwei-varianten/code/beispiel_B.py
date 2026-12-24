"""Example B: 3 cities, ALL recovery rates 1 and ALL mean immunity durations 200 for both variants;
only the contact matrices differ. Exact check with exakt.py."""
from fractions import Fraction as F
from exakt import report
f=lambda rows:[[F(z) for z in r.split()] for r in rows]
W=f(['6/143 40/143 20/143','50/17 10/17 0','100/119 100/119 20/119'])
M=f(['19/91 57/91 380/91','100/1921 200/1921 20/1921','80/1253 0 1600/1253'])
u=[F(z) for z in '1/8040 1/1608 1/2010'.split()]; v=[F(z) for z in '19/8040 1/8040 1/1005'.split()]
one=[F(1)]*3; d=[F(1,200)]*3
report('B',W,M,one,one,d,d,u,v)

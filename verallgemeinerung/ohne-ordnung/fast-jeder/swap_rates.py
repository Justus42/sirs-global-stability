"""Same start values, other rates: start file for fullsim. usage: swap_rates.py start-file rates-file out"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import export  # noqa: E402
L = open(sys.argv[1]).read().split('\n')
R = [x.split() for x in open(sys.argv[2]) if x[0] != '#']
eq, _ = export.equilibrium(R)
with open(sys.argv[3], 'w') as o:
    o.write('\n'.join([L[0]]+[' '.join(r)+' %.17g' % float(e[0][1]) for r, e in zip(R, eq)]+L[1+len(R):]))

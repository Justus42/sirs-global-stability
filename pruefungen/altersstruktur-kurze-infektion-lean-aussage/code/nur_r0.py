"""Section 4 of BEWEIS.md with own code (flow, phi, r0 of the earlier check.py): three equilibria with R0 near 1.
Stages of `sharp`: 1 (length .3/w), 1000 (.01/w), eps = .0005 e^(-wt) (length t), then a short infectious end."""
import sys; sys.path.insert(0, sys.argv[1])
from check import *
w, g = mpf(2), mpf(365)/14
for t in (1, 2, 4, 8):
    mp.dps = 60 + 12*t
    e = mpf('.0005')*w*exp(-w*t)
    st = [(mpf('.3')/w, w), (mpf('.01')/w, 1000*w), (mpf(t), e), (mpf('.001')/w, e)]
    v = phi(mpf(2), st, w, g)/phi(mpf(1), st, w, g) - 1
    level = (phi(mpf(1), st, w, g) + phi(mpf(2), st, w, g))/2
    signs = [phi(mpf(2)**(mpf(k)/2), st, w, g) > level for k in range(-80, 60)]
    print(f"t={t}: Phi(2)/Phi(1)-1 = {nstr(v,3)}  R0-1 = {nstr(r0(st,g)/level-1,3)}  equilibria {sum(a!=b for a,b in zip(signs,signs[1:]))}"
          f"  force if all were infected, most susceptible age: {nstr(1000*w*mpf('.001')/w/2/level,4)} per year")

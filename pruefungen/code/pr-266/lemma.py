"""Section 3 of PR 266: random attack on the lemma, and the missing condition min g >= max w.
Uses only levels.py (closed stage solution, 40 digits)."""
import random
from mpmath import mp, mpf, sqrt
from levels import F, elasticity, scan, EX, roots, fm
random.seed(1); worst = mpf(-10); N = 1500
for n in range(N):                      # rates on the boundary g = (1+c)w + (1+1/c)Jb with ONE c per case, random h
    k = random.randint(2, 8); ln = lambda s: mpf(repr(2.718281828**random.gauss(0, s)))
    L = [ln(1.5) for _ in range(k)]; b = [ln(3) for _ in range(k)]; w = [ln(3) for _ in range(k)]; c = ln(1.5)
    g = [(1 + c)*w[j] + (1 + 1/c)*b[j] for j in range(k)]; h = [ln(3) for _ in range(k)]
    worst = max(worst, elasticity(mpf(1), *[[mp.nstr(x, 30) for x in v] for v in (L, b, g, w, h)]))
print(f'{N} random cases on the boundary: largest dlnF/dlnJ = {mp.nstr(worst, 5)} (must be <= 0)')

print('\nmin g < max w: is there still at most one equilibrium with J max b <= (sqrt(min g) - sqrt(max w))^2 ?')
L, b, g, w, h = [list(x) for x in EX['wide malaria ranges']]
for wm in (4, 40, 100):                 # only the loss of protection in one stage (0.4 years) is changed
    w[3] = wm; p = (L, b, g, w, h); f, r = scan(p)
    bound = (sqrt(mpf('.5')) - sqrt(mpf(wm)))**2; R = (r[0] + r[1])/2 if len(r) == 2 else mpf(2)
    print(f'  max w = {wm}: bound {mp.nstr(bound, 5)}; levels at R0 = {mp.nstr(R, 5)}: J max b =', fm([10*x for x in roots(R, p)]))

print('\nnumbers of section 3: (sqrt(365/14)-sqrt(2))^2 =', mp.nstr((sqrt(mpf(365)/14) - sqrt(2))**2, 6))
print('constant rates g = 365/14, w = 2: force of infection at the endemic level = g w (R0-1)/(g+w)')
g, w = mpf(365)/14, mpf(2)
print('   ', ', '.join(f'R0={r}: {mp.nstr(g*w*(r-1)/(g+w), 4)}/year' for r in (2, 5, 8, 9, 10, 15)), '; 13.63 is reached at R0 =', mp.nstr(1 + (sqrt(g) - sqrt(w))**2*(g + w)/(g*w), 4))
for d, prot in ((14, 12), (11.2, 6), (4.8, 6), (21, 6), (14, 3)):
    print(f'    infection {d} days, protection {prot} months: bound', mp.nstr((sqrt(365/mpf(d)) - sqrt(mpf(12)/prot))**2, 4), '/year')

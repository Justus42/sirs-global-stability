"""Does the infection persist at the low level only because 22-year-olds infect others? Set their infectivity to 0."""
from recompute import Grid, equilibria
G = Grid(100)
print('as in Lean:                    levels', [round(x, 5) for x in equilibria(G)[0]], 'R0 %.3f' % equilibria(G)[1])
G.w_level = G.w44
eq, R0 = equilibria(G)
print('22-year-olds infect nobody:    levels', [round(x, 5) for x in eq], 'R0 %.3f' % R0,
      'infected in %:', [round(float(100 * (G.w_all @ G.stationary(J)[1]) / G.total), 2) for J in eq])

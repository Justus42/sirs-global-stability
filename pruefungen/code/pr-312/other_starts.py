"""Where does the outcome flip? Same start as in the picture (nobody immune, same infected share at every age)."""
from recompute import Grid, run
G = Grid(40)
end = lambda p: run(G, p / 100, 300)[0][-1]
lo, hi = 2.0, 3.0
for _ in range(5):
    m = (lo + hi) / 2
    if end(m) > 40: hi = m
    else: lo = m
print(f'goes down from {lo:.3f} %, up from {hi:.3f} % infected at the start')

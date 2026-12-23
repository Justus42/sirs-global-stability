"""Share of random rates covered by the older conditions (Typ I, Typ II with (P)), by (a), (b), and by either."""
import numpy as np
from model import draw


def older(c):
    if c.ka <= c.g:
        return c.nu <= c.ka and c.nu < c.g
    return c.nu < c.g and c.de * (c.ka - c.nu) < (c.g - c.nu) * (c.al + c.ka - c.nu)


rng = np.random.default_rng(0)
print("rates e^(-w) to e^w, a quarter of the draws with kappa = 0; births included in kappa, gamma, nu")
for w in (1, 3):
    cities = [draw(rng, None, w) for _ in range(20000)]
    for name, sel in (("kappa < gamma", [c for c in cities if c.ka < c.g]), ("kappa > gamma", [c for c in cities if c.ka > c.g])):
        a, b = np.array([older(c) for c in sel]), np.array([c.case() is not None for c in sel])
        print("w = %d, %s: older %.0f %%, (a) or (b) %.0f %%, together %.0f %%" % (w, name, 100 * a.mean(), 100 * b.mean(), 100 * (a | b).mean()))

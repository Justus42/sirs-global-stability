"""Random searches (float, only hints). Seed differs from the original interactive run, so counts vary slightly."""
import numpy as np
from modell import scan_n
names=('gleich','Variante','Stadt','frei')
for e in names:
    for a in names:
        print('gamma',a,'delta',e,' | '.join(f'n={n}: {len(b)}/{k}' for n in (2,3,5) for k,b in [scan_n((a,e),n,2)]))

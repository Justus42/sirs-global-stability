# positive control for the "two starts meet" test: same code, case with a known 2-period rhythm / no contraction
import numpy as np, thm
g=np.random.default_rng(5); N=4+8+4; n=S=0; bad=0; tot=0
while tot<40:
    y=g.normal(size=N); y[:4]-=.5
    try: x=thm.wave(y,1,4,40.,0,True,tot)
    except Exception: continue
    if x!=0: tot+=1; bad+=x<0
print("control g=40w, one city, 4 segments: starts that do not meet",bad,"of",tot)

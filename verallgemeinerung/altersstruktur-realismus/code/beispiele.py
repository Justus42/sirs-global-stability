"""Rounded example profiles (years, rates per year) and their window of several equilibria."""
import numpy as np
from fenster import window
# lengths, susceptibility b (max force at J = 1), g, w, h
EX = {
 # every rate inside the wide malaria ranges of weiten.py (infection 1 month-2 years, protection 3 months-20 years,
 # contagiousness up to 20-fold); only the ORDER in age is contrived
 'breite Malariaspannen': ([4.2, .85, .4, .4, .65, 5.8, 47.7], [.01, 1.4, 10, .01, .01, .05, .01], [12, 12, .5, .5, 12, .5, 12],
                           [.05, .05, .05, 4, .05, .05, 4], [1, 1, 1, 1, 1, 20, 1]),
 # ranges widened twofold on each side
 'zweifach geweitet':     ([4.2, .85, .4, .4, .65, 5.8, 47.7], [.005, 1.4, 20, .005, .005, .05, .005], [24, 24, .25, .25, 24, .25, 24],
                           [.025, .025, .025, 8, .025, .025, 8], [1, 1, 1, 1, 1, 80, 1]),
 # all four rates within a factor 100, life span 60 years
 'alle hoechstens 100-fach': ([9.5, 9.9, 4.3, 6.7, .3, 29.3], [.1, .4, .004, .004, .4, .004], [1.4, .014, .014, 1.4, .014, .014],
                           [.006, .006, .6, .006, .006, .006], [1, 1, 1, 1, 100, 100]),
}
if __name__ == '__main__':
    for n, e in EX.items():
        w = window(*e, J=np.geomspace(1e-3, 1e3, 500), n=60)
        print(n, None if w is None else 'R0 from %.3f to %.3f (width %.1f %%), folds J=%.3g, %.3g' % (*w['R0'], 100*(w['R0'][1]/w['R0'][0]-1), *w['J_fold']))

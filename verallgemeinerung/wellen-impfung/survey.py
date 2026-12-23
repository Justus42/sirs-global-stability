"""(1) largest spread (CV) of the immunity duration that still allows waves, over
R0 and G = immunity/infectious period; (2) its dependence on the course of infection."""
import sys
from multiprocessing import Pool
import numpy as np
from model import *

R = np.array([1.05, 1.1, 1.2, 1.28, 1.5, 2, 2.5, 3, 4, 5, 6.5, 8.2, 10, 15])
GS = np.array([5, 10, 15, 20, 30, 40, 52, 70, 100, 150, 220, 320, 450, 700, 1000])
courses = {"SIR": SIR, "latent period 0.5": Course(0.5, 1, 1), "latent 0.5, narrow": Course(0.5, 4, 4),
           "narrow infectious period": Course(0, 1, 4)}

def job(a):
    c, G, R0 = a
    return cv_max(R0, G, course=courses[c])

if __name__ == "__main__":
    with Pool(4) as P:
        m = np.array(P.map(job, [("SIR", G, r) for G in GS for r in R], 4)).reshape(len(GS), len(R))
        np.savetxt("results/cv_max.csv", np.c_[GS, m], delimiter=",", fmt="%.4f",
                   header="G," + ",".join(f"R0={r}" for r in R), comments="")
        print("largest CV with waves; rows G, columns R0 =", *R)
        for G, row in zip(GS, m):
            print(f"{G:6.0f} " + " ".join(f"{x:5.2f}" for x in row))
        print("\ndependence on the course of infection (G in units of the infectious period)")
        R2 = [1.28, 2, 3, 5, 8.2]
        for c in courses:
            for G in [20, 52, 380]:
                print(f"{c:26s} G={G:4d} " + " ".join(f"{x:5.2f}" for x in P.map(job, [(c, G, r) for r in R2])))

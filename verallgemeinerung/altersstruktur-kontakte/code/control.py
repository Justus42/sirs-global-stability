"""Positive control: the three separable examples of ../../altersstruktur-lange-immunitaet (proved
unstable there) must come out of the full-matrix code with the same eigenvalues."""
from core import *
EX = {"M10": ([2, 2, 71], [4, 3, 1], [1, 4, 1], .1, 52, .03, 0.059746573803 + 1.639978928800j),
      "M5": ([1.5, 1.5, 72], [5, 3, 1], [1, 5, 1], .2, 52, .05, 0.050509868539 + 2.140082811188j),
      "M2": ([1, 1, 73], [15, 6, 1], [1, 15, 1], .5, 52, .04, 0.250087247970 + 3.242126818821j)}
for name, (d, b, H, w, g, J, ref) in EX.items():
    n = 150
    a = (np.arange(n) + .5) / 2
    k = np.searchsorted(np.cumsum(d), a)
    b, H = np.array(b, float)[k], np.array(H, float)[k]
    m = models("SIRS", g, w)
    st = Steady(m, J * b, h=.5)
    K = np.outer(b, H)
    K *= J / (K @ st.P / b)[0]
    z = leading(st, K)
    print(name, "eigenvalue", np.round(z, 10), "| proved value", ref, "| difference %.1e" % abs(z - ref),
          "| unstable count", winding(st, K))

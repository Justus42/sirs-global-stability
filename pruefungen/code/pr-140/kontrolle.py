"""Kontrollen zu zertifikat.py. Aufruf: python3 kontrolle.py <welle.npz>
1. V gegen Differenzenquotienten des Flusses aus einem anderen Loeser (scipy, log-Koordinaten).
2. Bekannt falsche Eingaben muessen auffallen: Drehung in die falsche Richtung, Ruhelage, falsche Dauer.
3. Wie stark haengt A_le von der Phasenbedingung l ab?  4. Schranken zwischen den Gitterpunkten."""
import sys
import numpy as np
from scipy.integrate import solve_ivp
import zertifikat as Z

N = Z.N; d = np.load(sys.argv[1]); x, tau, V1 = d["x"], float(d["tau"]), d["V1"]
def f(s, X):
    z, q = np.exp(X[:N]), np.exp(X[N:] / 20)
    return tau * np.concatenate([Z.mf * (1 / z - 1 / (np.roll(q, 1) * np.roll(z, 1))), 20 * Z.cf * (1 / q - z)])
flow = lambda X: solve_ivp(f, (0, 1), X, method="DOP853", rtol=1e-13, atol=1e-14).y[:, -1]
end = flow(x); shift = np.concatenate([np.roll(x[:N], 1), np.roll(x[N:], 1)]); back = np.concatenate([np.roll(x[:N], -1), np.roll(x[N:], -1)])
print("1. Endlage gegen gedrehten Start, anderer Loeser: %.2e" % np.abs(end - shift).max())
rng = np.random.default_rng(1); e = 0
for _ in range(20):
    v = rng.standard_normal(2 * N); h = 1e-5
    e = max(e, np.abs((flow(x + h * v) - flow(x - h * v)) / (2 * h) - V1 @ v).max())
print("   V(1) v gegen Differenzenquotient, 20 zufaellige v: %.2e (erlaubt waeren 1e-5 Defekt)" % e)
print("2. falsche Drehrichtung: Abstand %.3f; ohne Drehung: %.3f" % (np.abs(end - back).max(), np.abs(end - x).max()))
one = np.ones(N); l = np.zeros(2 * N); l[199] = 1
pieces = [([[Z.arb(1)] + [Z.arb(0)] * Z.ORD for _ in range(N)],) * 2] * Z.STEPS
_, Ve = Z.variation(pieces, 1.0)
s = np.linalg.svd(Z.newton_matrix(Ve, one, one, l), compute_uv=False)
print("   Ruhelage z=q=1: kleinster Singulaerwert von M %.1e, max/min z = 1: A_inv und not_const schliessen sie aus" % s[-1])
z1, q1 = np.exp(end[:N]), np.exp(end[N:] / 20)
al = []
for k in range(2 * N):
    l = np.zeros(2 * N); l[k] = 1
    al.append(np.abs(np.linalg.inv(Z.newton_matrix(V1, z1, q1, l))).sum(1).max())
al = np.array(al)
print("3. A_le fuer l = Einheitsvektor k: k=199: %.0f, kleinster %.0f (k=%d), groesster %.2e; %d von 400 bleiben unter 3600" % (al[199], al.min(), al.argmin(), al.max(), (al <= 3600).sum()))
hs = 0.5 / (Z.STEPS * 50); T = tau
dl = T * 1.5 * hs
print("4. Zuschlag zwischen den Gitterpunkten: z relativ %.1e, q relativ %.1e, speed %.4f, rate %.4f, V_le %.3f" % (dl, dl / 20, 5.4 * dl, T * (2.86 + 2.5) * 1.06 * dl, 5.4 * T * 2.6 * hs * 5))

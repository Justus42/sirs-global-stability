"""Pruefung von PR 140: die Raten aus Network.lean, unabhaengig nachgebaut.
Teil 1 exakt (Fractions, K = 10^32): Gleichgewicht, Vorzeichen, R0, Bedingungen (Z) und (B).
Teil 2: das Modell in den urspruenglichen Gleichungen (x, y, z je Stadt) fuer K = 10^3 bis 10^6, Start auf der
Welle; nach der Zeit tau soll der Zustand um ein Paar weitergerueckt sein, bis auf O(1/K).
Teil 3: lineare Stabilitaet des Gleichgewichts im Grenzmodell (threshold_any_deaths verlangt Stabilitaet).
Aufruf: python3 netz.py <welle.npz>
"""
import sys, time
from fractions import Fraction as Fr
import numpy as np, scipy.sparse as sp
from scipy.integrate import solve_ivp

N = 200
def rates(K, F=Fr):
    m, c = F(399) / F(2000), F(2847) / F(1000000)
    M = dict(g=K - m / K, d=K * (K**2 - 2 * m) / (K**2 - m), S=K, I=m / K, R=K * m / (K**2 - m))
    C = dict(g=K / 2, d=2 * K / (c * K + 1), S=1 / K, I=K / 2, R=K * (c * K - 1) / (c * K + 1))
    wMC = K**2 / (2 * m) * K**2                                   # Gewicht M_j <- C_{j-1}
    wCM = (c + 1 / K) * (2 * m * (K + 1) / K**2)                   # Gewicht C_j <- M_j
    return m, c, M, C, wMC, wCM

def exact():
    K = Fr(10)**32
    m, c, M, C, a, b = rates(K)
    print("alle Raten > 0:", all(v > 0 for v in list(M.values()) + list(C.values()) + [a, b]))
    # Gleichgewicht, symmetrisch: loese je Stadt aus den Modellgleichungen und vergleiche mit 1/aM, 1/aC
    eM = (K / (K + 1), K**2 / (2 * m * (K + 1)), (K**2 - m) / (2 * m * (K + 1)))
    eC = (1 / (1 + c * K), 1 / K**2, 1 / (2 * K**2))
    def field(p, s, inf): x, y, z = s; return (p["S"] * (1 - x) + p["d"] * z - x * inf, x * inf - (p["g"] + p["I"]) * y, p["g"] * y - (p["d"] + p["R"]) * z)
    print("Gleichgewicht: Feld M", field(M, eM, a * eC[1]) == (0, 0, 0), " Feld C", field(C, eC, b * eM[1]) == (0, 0, 0))
    r02 = a * b / ((M["g"] + M["I"]) * (C["g"] + C["I"]))
    print("R0^2 = (cK+1)(K+1)/K exakt:", r02 == (c * K + 1) * (K + 1) / K, " R0 = %.4g" % float(r02)**.5)
    for name, p, s, F_ in (("M", M, eM, a * eC[1]), ("C", C, eC, b * eM[1])):
        r, e, A = p["g"] + p["I"], p["d"] + p["R"], p["S"]
        # (Z): tau positive Wurzel von g t^2 - (r-e) t - d; (Z) <=> tau <= T := (2r - A)/(2g) <=> T>0 und g T^2-(r-e)T-d >= 0
        T = (2 * r - A) / (2 * p["g"]); Z = T > 0 and p["g"] * T * T - (r - e) * T - p["d"] >= 0
        eps = min(A, r * A * e / (r * e - p["g"] * p["d"]), (e * A * e + A * r * r + p["g"] * p["d"] * (r + A + e)) / (r * r + e * e + 2 * p["g"] * p["d"]))
        q = A / (A * s[0])
        B = (F_ < eps * (1 + q) and F_ < 2 * (eps - A + A * q)) if q >= 1 else F_ < 2 * eps * q
        print("Stadt %s: muS/muI = %.3g, muS/muR = %.3g, r=e: %s, F* = %.3g, eps = %.3g, (Z): %s, (B): %s" % (name, float(p["S"] / p["I"]), float(p["S"] / p["R"]), r == e, float(F_), float(eps), Z, B))

def simulate(K, z0, q0, tau):
    m, c, M, C, a, b = rates(float(K), float)
    pr = (np.arange(N) - 1) % N
    # Zustand: xM,yM,zM,xC,yC,zC; Einheiten = Gleichgewicht (nur Skalierung der Unbekannten)
    E = [K / (K + 1), K**2 / (2 * m * (K + 1)), (K**2 - m) / (2 * m * (K + 1)), 1 / (1 + c * K), 1 / K**2, 1 / (2 * K**2)]
    E = np.array(E)[:, None]
    def f(t, w):
        x, y, z, X, Y, Z = w.reshape(6, N) * E
        iM, iC = x * a * Y[pr], X * b * y
        d = np.array([M["S"] * (1 - x) + M["d"] * z - iM, iM - (M["g"] + M["I"]) * y, M["g"] * y - (M["d"] + M["R"]) * z,
                      C["S"] * (1 - X) + C["d"] * Z - iC, iC - (C["g"] + C["I"]) * Y, C["g"] * Y - (C["d"] + C["R"]) * Z])
        return (d / E).reshape(-1)
    I = sp.identity(N, format="csr"); Pm = sp.csr_matrix((np.ones(N), (np.arange(N), pr)), shape=(N, N)); e = E[:, 0]
    D = sp.diags
    def jac(t, w):
        x, y, z, X, Y, Z = w.reshape(6, N) * E
        B = [[None] * 6 for _ in range(6)]
        B[0][0] = D(-M["S"] - a * Y[pr]); B[0][2] = M["d"] * I; B[0][4] = -D(x * a) @ Pm
        B[1][0] = D(a * Y[pr]); B[1][1] = -(M["g"] + M["I"]) * I; B[1][4] = D(x * a) @ Pm
        B[2][1] = M["g"] * I; B[2][2] = -(M["d"] + M["R"]) * I
        B[3][3] = D(-C["S"] - b * y); B[3][5] = C["d"] * I; B[3][1] = -D(X * b)
        B[4][3] = D(b * y); B[4][1] = D(X * b); B[4][4] = -(C["g"] + C["I"]) * I
        B[5][4] = C["g"] * I; B[5][5] = -(C["d"] + C["R"]) * I
        for i in range(6):
            for j in range(6):
                if B[i][j] is not None: B[i][j] = B[i][j] * (e[j] / e[i])
        return sp.bmat(B, format="csc")
    V = q0 * z0; phi = V[pr]
    w0 = np.concatenate([z0 / phi, z0, z0, q0, V, V])
    s = solve_ivp(f, (0, tau), w0, method="Radau", jac=jac, rtol=1e-8, atol=1e-10)
    w = s.y[:, -1].reshape(6, N); w0 = w0.reshape(6, N)
    return s, max(np.abs(np.log(w[k] / w0[k][pr])).max() for k in range(6)), max(np.abs(np.log(w[k] / w0[k])).max() for k in range(6))

if __name__ == "__main__":
    exact()
    d = np.load(sys.argv[1]); z0, q0, tau = np.exp(d["x"][:N]), np.exp(d["x"][N:] / 20), float(d["tau"])
    for K in (1e3, 1e4, 1e5, 1e6):
        t = time.time(); s, err, err0 = simulate(K, z0, q0, tau)
        print("K=%.0e: %s, Abweichung von der um ein Paar gedrehten Lage (log, alle 6 Groessen) %.3e, von der ungedrehten %.3f  [%d Schritte, %.0f s]" % (K, s.success, err, err0, s.t.size, time.time() - t), flush=True)
    m, c = 399 / 2000, 2847 / 1e6
    lam = [np.linalg.eigvals(np.array([[m * (np.exp(-1j * k) - 1), m * np.exp(-1j * k)], [-c, -c]])).real.max() for k in 2 * np.pi * np.arange(N) / N]
    print("Gleichgewicht im Grenzmodell: groesster Realteil %.3e (Mode %d)" % (max(lam), int(np.argmax(lam))))

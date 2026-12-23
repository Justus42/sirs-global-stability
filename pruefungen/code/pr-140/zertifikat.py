"""Pruefung von PR 140: Ist `Certificate (Fin 200) prev` fuer die gemeinte Welle erfuellbar?

Eigener Code, benutzt aus dem Pull Request nur den Startwert wave_start.npy (und auch den nur als ersten
Schaetzwert fuer Newton). Baut stueckweise Taylorpolynome fuer z, q (Kugelarithmetik, 200 Bit) und V
(double) und wertet jedes Feld der Struktur aus. Aufruf: python3 zertifikat.py <wave_start.npy> <ausgabe.npz>
"""
import sys
import numpy as np
from flint import arb, ctx

ctx.prec = 200
N = 200
STEPS, ORD = 20, 26           # Teilstuecke in [0,1], Grad der Taylorpolynome
m, c = arb(399) / 2000, arb(2847) / 1000000
mf, cf = 399 / 2000, 2847 / 1e6
pr = np.array([(j - 1) % N for j in range(N)])   # prev = Equiv.subRight 1


def mul(a, b, k):
    return arb.dot(a[:k + 1], b[k::-1]) if hasattr(arb, "dot") else sum((a[i] * b[k - i] for i in range(k + 1)), arb(0))


def taylor(z0, q0, tau, h):
    """Koeffizienten in t=(s-s0)/h. z'=tau h m(1 - z/(q_ z_)), q'=tau h c(1 - q z)."""
    z = [[x] for x in z0]; q = [[x] for x in q0]
    qz = [[] for _ in range(N)]; r = [[] for _ in range(N)]     # q z und 1/(q z)
    a, b = tau * h * m, tau * h * c
    for k in range(ORD):
        for j in range(N):
            p = sum((q[j][i] * z[j][k - i] for i in range(k + 1)), arb(0)); qz[j].append(p)
            if k == 0: r[j].append(1 / p)
            else: r[j].append(-sum((qz[j][i] * r[j][k - i] for i in range(1, k + 1)), arb(0)) * r[j][0])
        for j in range(N):
            s = sum((z[j][i] * r[pr[j]][k - i] for i in range(k + 1)), arb(0))
            z[j].append(((a if k == 0 else 0) - a * s) / (k + 1))
            q[j].append(((b if k == 0 else 0) - b * qz[j][k]) / (k + 1))
    mid = lambda f: [[x.mid() for x in row] for row in f]
    return mid(z), mid(q)      # exakte (dyadische) Zahlen


def flow(x, tau):
    """x=(log z, 20 log q). Liefert die Polynomstuecke und den Endwert."""
    z0 = [x[j].exp().mid() for j in range(N)]; q0 = [(x[N + j] / 20).exp().mid() for j in range(N)]
    h = arb(1) / STEPS; out = []
    for _ in range(STEPS):
        z, q = taylor(z0, q0, tau, h); out.append((z, q))
        z0 = [sum(p, arb(0)).mid() for p in z]; q0 = [sum(p, arb(0)).mid() for p in q]
    return out, z0, q0


def rhs(z, q):
    return np.concatenate([mf * (1 / z - 1 / (q[pr] * z[pr])), 20 * cf * (1 / q - z)])


def lin(z, q, v):
    """lin aus Limit.lean, spaltenweise; v hat Form (2N, k)."""
    a, b = v[:N], v[N:]
    return np.vstack([mf * ((a[pr] + b[pr] / 20) / (q[pr] * z[pr])[:, None] - a / z[:, None]),
                      -cf * b / q[:, None] - 20 * cf * z[:, None] * a])


def series_inv(a):
    r = np.zeros_like(a); r[0] = 1 / a[0]
    for k in range(1, len(a)): r[k] = -np.einsum("ij,ij->j", a[1:k + 1], r[k - 1::-1][:k]) * r[0]
    return r


def series_mul(a, b):
    return np.array([np.einsum("ij,ij->j", a[:k + 1], b[k::-1][:k + 1]) for k in range(len(a))])


VORD = 14
def variation(pieces, tau):
    """Stueckweise Polynome fuer V in double."""
    V = np.eye(2 * N); h = 1 / STEPS; out = []
    for z, q in pieces:
        zf = np.array([[float(x) for x in p[:VORD]] for p in z]).T; qf = np.array([[float(x) for x in p[:VORD]] for p in q]).T
        iz, iq, iqz = series_inv(zf), series_inv(qf), series_inv(series_mul(zf, qf))
        C = [V]
        for k in range(VORD - 1):
            S = np.zeros_like(V)
            for i in range(k + 1):
                W = C[k - i]; a, b = W[:N], W[N:]
                S[:N] += mf * ((a[pr] + b[pr] / 20) * iqz[i][pr][:, None] - a * iz[i][:, None])
                S[N:] += -cf * b * iq[i][:, None] - 20 * cf * zf[i][:, None] * a
            C.append(tau * h * S / (k + 1))
        out.append(C); V = sum(C)
    return out, V


def P():
    Q = np.zeros((2 * N, 2 * N)); Q[np.arange(N), pr] = 1; Q[N + np.arange(N), N + pr] = 1
    return Q


def newton_matrix(V1, z1, q1, l):
    M = np.zeros((2 * N + 1, 2 * N + 1))
    M[:-1, :-1] = V1 - P(); M[:-1, -1] = rhs(z1, q1); M[-1, :-1] = l
    return M


def solve(x, tau, phase=199, verbose=True):
    x = [arb(float(t)) for t in x]; tau = arb(float(tau))
    l = np.zeros(2 * N); l[phase] = 1
    for it in range(25):
        pieces, z1, q1 = flow(x, tau)
        end = [t.log() for t in z1] + [20 * t.log() for t in q1]
        res = [end[i] - (x[pr[i]] if i < N else x[N + pr[i - N]]) for i in range(2 * N)]
        e = max(abs(float(t)) for t in res)
        if verbose: print("  Newton", it, "Residuum %.2e" % e, "tau-1 = %.6e" % (float(tau - 1)))
        if e < 1e-30: break
        if it < 6:
            _, V1 = variation(pieces, float(tau))
            A = np.linalg.inv(newton_matrix(V1, np.array([float(t) for t in z1]), np.array([float(t) for t in q1]), l))
        sc = arb(e); d = A @ np.append([float(t / sc) for t in res], 0.0)
        lam = min(1.0, 0.3 / (np.abs(d).max() * e))
        x = [(x[i] - sc * arb(float(lam * d[i]))).mid() for i in range(2 * N)]
        tau = (tau - sc * arb(float(lam * d[-1]))).mid()
    return x, tau, pieces, z1, q1


def defects(pieces, tau):
    """Strenge obere Schranke fuer z_defect und q_defect ueber ganz [0,1] (Betragssumme der Koeffizienten)."""
    h = arb(1) / STEPS; dz = dq = 0.0
    def pmul(a, b):
        r = [arb(0)] * (len(a) + len(b) - 1)
        for i, s in enumerate(a):
            for j, t in enumerate(b): r[i + j] += s * t
        return r
    for z, q in pieces:
        for j in range(N):
            i = pr[j]
            zd = [z[j][k] * k / h for k in range(1, ORD + 1)]; qd = [q[j][k] * k / h for k in range(1, ORD + 1)]
            qz = pmul(q[i], z[i])
            R = pmul(zd, qz)
            for k, t in enumerate(qz): R[k] -= tau * m * t
            for k, t in enumerate(z[j]): R[k] += tau * m * t
            dz = max(dz, float(sum((abs(t) for t in R), arb(0)).upper()))
            S = pmul(q[j], z[j]); S = [tau * c * t for t in S]; S[0] -= tau * c
            for k, t in enumerate(qd): S[k] += t
            dq = max(dq, float(20 * sum((abs(t) for t in S), arb(0)).upper()))
    # Nenner: z q_ z_ >= 0.08*0.92*0.08,  q >= 0.92 (Feld `range`)
    return dz / (0.08 * 0.92 * 0.08), dq / 0.92


def report(x, tau, pieces, z1, q1, sub=50, rounding=4, phase=199):
    t = np.arange(sub + 1) / sub
    pw = t[:, None] ** np.arange(ORD + 1)
    Vp, V1 = variation(pieces, float(tau)); tf = float(tau)
    pv = t[:, None] ** np.arange(VORD); dpv = np.zeros_like(pv); dpv[:, 1:] = np.arange(1, VORD) * t[:, None] ** np.arange(VORD - 1)
    r = dict(zmin=9, zmax=0, qmin=9, qmax=0, speed=0, rate=-9, V=0, Vd=0)
    for (z, q), C in zip(pieces, Vp):
        zf = pw @ np.array([[float(a) for a in p] for p in z]).T; qf = pw @ np.array([[float(a) for a in p] for p in q]).T
        C = np.array(C)
        for i in range(sub + 1):
            Z, Q = zf[i], qf[i]
            r["zmin"] = min(r["zmin"], Z.min()); r["zmax"] = max(r["zmax"], Z.max())
            r["qmin"] = min(r["qmin"], Q.min()); r["qmax"] = max(r["qmax"], Q.max())
            r["speed"] = max(r["speed"], np.abs(rhs(Z, Q)).max())
            r["rate"] = max(r["rate"], (tf * mf * (1.05 / (Q[pr] * Z[pr]) - 1 / Z)).max())
            if i % 5 == 0:
                V = np.tensordot(pv[i], C, 1); dV = np.tensordot(dpv[i], C, 1) * STEPS
                r["V"] = max(r["V"], np.abs(V).sum(1).max())
                r["Vd"] = max(r["Vd"], np.abs(dV - tf * lin(Z, Q, V)).sum(1).max())
    dz, dq = defects(pieces, tau)
    z0 = [p[0] for p in pieces[0][0]]; q0 = [p[0] for p in pieces[0][1]]
    zc = max(float(abs(z1[j] - z0[pr[j]]).upper()) for j in range(N)); qc = max(float(abs(q1[j] - q0[pr[j]]).upper()) for j in range(N))
    zf1 = np.array([float(a) for a in z1]); qf1 = np.array([float(a) for a in q1])
    l = np.zeros(2 * N); l[phase] = 1
    M = newton_matrix(V1, zf1, qf1, l); Ai = np.linalg.inv(M); A = np.round(Ai, rounding)
    AL = np.abs(A).sum(1).max(); AI = np.abs(np.eye(2 * N + 1) - A @ M).sum(1).max()
    z0f = np.array([float(a) for a in z0])
    rows = [("tau_near", abs(tf - 1), 1e-4), ("range z >=", r["zmin"], 0.08), ("range z <=", r["zmax"], 1.55),
            ("range q >=", r["qmin"], 0.92), ("range q <=", r["qmax"], 1.08), ("z_defect (streng)", dz, 1e-13), ("q_defect (streng)", dq, 1e-13),
            ("z_close (streng)", zc, 5e-15), ("q_close (streng)", qc, 4e-15), ("speed", r["speed"], 1.5), ("rate", r["rate"], 1.6),
            ("V_le", r["V"], 2.6), ("V_defect", r["Vd"], 1e-5), ("A_le (A auf %d Stellen)" % rounding, AL, 3600), ("A_inv", AI, 0.2),
            ("not_const max/min z(0)", z0f.max() / z0f.min(), 1.01)]
    print("%-28s %14s %10s %s" % ("Feld", "Wert", "Schranke", "Reserve"))
    for n, v, b in rows:
        low = n.endswith(">=") or n.startswith("not")
        ok = v >= b if low else v <= b
        res = (v / b - 1) if low else (1 - v / b)
        print("%-28s %14.6g %10.4g %s" % (n, v, b, ("ok, %.2f %%" % (100 * res)) if ok else "VERLETZT"))
    return Ai, M, V1


if __name__ == "__main__":
    a = np.load(sys.argv[1]).reshape(-1)
    x0 = np.concatenate([a[:N], 20 * a[N:]])
    x, tau, pieces, z1, q1 = solve(x0, 1.0)
    Ai, M, V1 = report(x, tau, pieces, z1, q1)
    ev = np.linalg.eigvals(np.linalg.solve(P(), V1)); ev = ev[np.argsort(-np.abs(ev))]
    print("Betraege der groessten Floquet-Multiplikatoren:", np.round(np.abs(ev[:6]), 6))
    R = np.abs(Ai).sum(1); print("groesste Zeilensumme von A in Zeile", R.argmax())
    np.savez(sys.argv[2], x=np.array([float(t) for t in x]), tau=float(tau), V1=V1)

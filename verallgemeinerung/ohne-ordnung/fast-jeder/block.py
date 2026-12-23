"""Waves on a ring of n identical blocks, each block a chain of full SIRS cities (no limit), and their Floquet exponents.
City parameters: ln A, ln F, s, ln r, ln e with B = F/(1 + exp(s)), see gegenbeispiel/wave.py; every choice gives positive rates."""
import os
import sys
import numpy as np
import scipy.linalg as sl
import scipy.optimize as so
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ring  # noqa: E402,F401
import wave as wv  # noqa: E402


def tochain(q):
    """(K,5) parameters -> logs of A,F,B,r,e"""
    q = np.array(q, float).reshape(-1, 5)
    Q = q.copy()
    Q[:, 2] = q[:, 1]-np.logaddexp(0, q[:, 2])
    return Q


def chain(G, l, q):
    """output ln v, Jacobian, derivative by a common factor on all rates; list of city states"""
    Q = tochain(q)
    J, P, st, x = np.eye(G.N), np.zeros(G.N), [], l
    for k in range(len(Q)):
        y, Jk, Pk, p, v, u = wv.city(G, x, np.exp(Q[k]))
        J, P = Jk@J, Jk@P+Pk.sum(1)
        st.append((np.exp(x), p, v, np.exp(Q[k])))
        x = y
    return x, J, P, st


def wave(G, l, q, n, tol=1e-9, it=25, H=None, free=2):
    """solve for the wave of period 1; the common factor on all rates is the free unknown. returns l, q, residual, states.
    With H given: mean(phi-1-ln phi) = H is prescribed and parameter number free (default s of city 1) is a second unknown,
    this passes folds."""
    q = np.array(q, float).reshape(-1, 5)
    E, N = G.ev(G.t+1/n), G.N
    ref, dl = l.copy(), G.D@l*G.wt
    dl /= np.linalg.norm(dl)
    m = 1 if H is None else 2
    w = np.r_[np.sqrt(N*G.wt), np.full(m, .3*np.sqrt(N))]
    best = 1e9
    for _ in range(it):
        o, J, P, st = chain(G, l, q)
        r = np.r_[l-E@o, dl@(l-ref)]
        if m > 1:
            r = np.r_[r, G.H(l)-H]
        nr = np.abs(r).max()
        if nr < tol or not np.isfinite(nr) or nr > 30*best:
            break
        best = min(best, nr)
        JJ = np.zeros((N+m, N+m))
        JJ[:N, :N], JJ[:N, N], JJ[N, :N] = np.eye(N)-E@J, -E@P, dl
        if m > 1:
            q1 = q.copy()
            q1.flat[free] += 1e-5
            JJ[:N, N+1] = -E@(chain(G, l, q1)[0]-o)/1e-5
            JJ[N+1, :N] = G.wt*(np.exp(l)-1)
        try:
            s = w*np.linalg.solve(JJ*w, -r)
        except np.linalg.LinAlgError:
            return l, q, np.inf, st
        s *= min(1, .4/np.abs(s).max())
        l, q = l+s[:N], q+s[N]*np.array([1, 1, 0, 1, 1])
        if m > 1:
            q.flat[free] += s[N+1]
    return l, q, nr, st


class Op:
    """T(z) = E J(z) - I with d/dt replaced by d/dt + z, and dT/dz"""
    def __init__(s, G, st, n):
        s.G, s.st, s.E = G, st, G.ev(G.t+1/n)

    def T(s, z):
        N, I, J, dJ = s.G.N, np.eye(s.G.N), None, None
        D = s.G.D+z*I
        for f, p, v, (A, F, B, r, e) in s.st:
            Vr, Ee = np.linalg.inv(D+r*I)*r, np.linalg.inv(D+e*I)*e
            dVr, dE = -Vr@Vr/r, -Ee@Ee/e
            EV = Ee@Vr
            dEV = dE@Vr+Ee@dVr
            M = np.linalg.inv(D+np.diag(A+F*f)-B*EV*f)            # delta p = M (-F f p + B E V f p) xi
            dM = -M@(M-B*(dEV*f)@M)
            R = B*EV*(f*p)-np.diag(F*f*p)
            dR = B*dEV*(f*p)
            dp, ddp = M@R, dM@R+M@dR
            W = np.diag(f*p)+f[:, None]*dp
            K = Vr@W/v[:, None]
            dK = (dVr@W+Vr@(f[:, None]*ddp))/v[:, None]
            J, dJ = (K, dK) if J is None else (K@J, dK@J+K@dJ)
        return s.E@J-I, s.E@dJ


def near(op, z0, k=6, rad=2.):
    """exponents near z0 by the linearised problem (T + d*delta) psi = 0"""
    T, d = op.T(z0)
    w, V = sl.eig(np.linalg.solve(T, -d))           # 1/delta
    o = np.argsort(-abs(w))[:k]
    return [(z0+1/w[i], V[:, i]) for i in o if abs(1/w[i]) < rad]


def refine(op, z, psi, it=10, tol=1e-9):
    a = psi.conj()/np.vdot(psi, psi)
    for _ in range(it):
        T, d = op.T(z)
        s = np.linalg.solve(np.block([[T, (d@psi)[:, None]], [a[None], np.zeros((1, 1))]]), -np.r_[T@psi, a@psi-1])
        psi, z = psi+s[:-1], z+s[-1]
        if abs(s[-1]) < tol:
            return z, psi, True
    return z, psi, False


def real_roots(op, lo=-.6, hi=2.5, k=50):
    """real exponents apart from the trivial one: zeros of det T(z)/z"""
    def g(z):
        s, L = np.linalg.slogdet(op.T(z)[0].real)
        return s*np.sign(z)*np.exp(np.clip(L-L0, -200, 200))/abs(z)
    L0 = np.linalg.slogdet(op.T(.3)[0].real)[1]
    z = np.linspace(lo, hi, k)
    z[abs(z) < 1e-3] = 1e-3
    v = [g(x) for x in z]
    return [so.brentq(g, a, b, xtol=1e-7) for a, b, p, q in zip(z, z[1:], v, v[1:]) if p*q < 0]


SHIFTS = (.05, .05+2j, .05+4j, .05+6j, .05+9j, .05+12j, .05+15j)


def _part(a):
    op, floor, what = a
    if isinstance(what, tuple):
        return [(z+0j, None) for z in real_roots(op, *what)]
    out = []
    for z, psi in near(op, what):
        if z.real < floor-.2 or any(abs(z-y) < 1e-3 for y, _ in out):
            continue
        z, psi, ok = refine(op, z, psi)
        if ok and z.real > floor and abs(z.imag) > 1e-6:
            out.append((z, psi) if z.imag > 0 else (z.conjugate(), psi.conj()))
    return out


def exponents(op, floor=-.5, shifts=SHIFTS, pool=None):
    """all exponents found with Re > floor, Im >= 0, apart from the trivial one"""
    e = np.r_[max(floor, -1.), -.1, .15, 1., 2.5]
    jobs = [(op, floor, z) for z in shifts]+[(op, floor, (a, b, k)) for a, b, k in zip(e, e[1:], (16, 16, 12, 8))]
    out = []
    for part in (pool.map if pool else map)(_part, jobs):
        for z, psi in part:
            if all(abs(z-y) > 1e-5 for y, _ in out):
                out.append((z, psi))
    return sorted(out, key=lambda t: -t[0].real)

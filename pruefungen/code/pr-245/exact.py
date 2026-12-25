"""Second rigorous program for the example of SATZ.md, section 7 (exponential protection, 100 clock stages), Arb balls.
Own route: the linear system is solved stage by stage for one unknown (restarts); no polynomial, no code of the author.
Existence and uniqueness of a zero: interval Newton in a ball. Number of zeros with Re z > 0: rigorous winding number."""
import sys
from flint import acb, arb, ctx, fmpq
ctx.prec = 200
T, M, F = fmpq(52), fmpq(93), fmpq(1, 260); lam = arb(1 / T)

def setup(m):
    r = arb(fmpq(m) / M); f = arb(F)
    # E and Q per restart, stage by stage: p' = in - (lam+r) p, s' = in + lam p - (F+r) s
    p, s = [], []; ip, is_ = arb(1), arb(0)
    for i in range(m):
        pi = ip / (lam + r); si = (is_ + lam * pi) / (f + r); p.append(pi); s.append(si); ip, is_ = r * pi, r * si
    P, S = sum(p, arb(0)), sum(s, arb(0))
    # y + B(P+S) = 1,  y = F S B (gamma = 1, infections = recoveries),  R0 = 1/(B S)
    INT[m] = P + S; B = 1 / (P + S + f * S); y = f * S * B; R0 = 1 / (B * S); dose = B * (1 - f * S)
    return r, f, [B * x for x in s], y, R0, dose

def H(z, m, st, der=False):
    """determinant of (restarts b, infected delta); s-perturbation gets -beta*s*_i*delta in every stage. With derivative if asked."""
    r, f, s, y, R0, _ = st; O = acb(0)
    ip, dip = acb(1), O; ib, dib = O, O; ix, dix = O, O                      # inflows: p, s from b, s from delta
    Lb, dLb, Sb, dSb, X, dX = O, O, O, O, O, O
    a = 1 / (z + lam + r); c = 1 / (z + f + r)
    for i in range(m):
        p = ip * a; dp = dip * a - p * a
        u = (ib + lam * p) * c; du = (dib + lam * dp) * c - u * c
        x = (ix - R0 * s[i]) * c; dx = dix * c - x * c
        Lb += p + u; dLb += dp + du; Sb += u; dSb += du; X += x; dX += dx
        ip, dip, ib, dib, ix, dix = r * p, r * dp, r * u, r * du, r * x, r * dx
    # b Lb + delta X = -delta,  z delta = F (b Sb + delta X)
    h = Lb * (z - f * X) + f * Sb * (1 + X)
    if not der: return h
    return h, dLb * (z - f * X) + Lb * (1 - f * dX) + f * dSb * (1 + X) + f * Sb * dX

def Hc(z, m, st):
    """The same determinant in closed form (sums of exponentials against the Erlang survival function); singular formula at z = 0, F, lam-F."""
    r, f, _, y, R0, _ = st; B = (1 - y) / INT[m]; k = lam / (f - lam)
    phi = lambda c: (1 - (r / (r + c)) ** m) / c
    pl, pf = phi(z + lam), phi(z + f)
    Lb = (1 + k) * pl - k * pf; Sb = k * (pl - pf)
    pl0, pf0 = phi(acb(lam)), phi(acb(f))
    X = -R0 * B * k * ((pl0 - pf) / (z + f - lam) - (pf0 - pf) / z)
    return Lb * (z - f * X) + f * Sb * (1 + X)

INT = {}
def H2(z, m, st):
    """closed form away from z = 0, stage recursion near it"""
    return H(z, m, st) if abs(z.imag.mid()) < arb("0.004") and abs(z.real.mid()) < arb("0.1") else Hc(z, m, st)

def newton(z0, m, st):
    z = acb(z0)
    for _ in range(12):
        h, d = H(z, m, st, True); z = z - h / d; z = acb(z.real.mid(), z.imag.mid())
    for k in range(8, 40):
        rad = arb(10) ** -k; Z = acb(z.real + arb(0, 1) * rad, z.imag + arb(0, 1) * rad)
        try: N = z - H(z, m, st) / H(Z, m, st, True)[1]
        except Exception: continue
        if Z.contains_interior(N) if hasattr(Z, "contains_interior") else (Z.real.contains_interior(N.real) and Z.imag.contains_interior(N.imag)): return N
    return None

def winding(m, st):
    """Zeros with Re z > 0 on a half disc of radius 20. Outside there are none: a zero is an eigenvalue of the stage matrix, whose
    column sums of absolute values are at most max(2(lam+r), 2(F+r), 4) < 20 (r = m/93 per infectious period, m <= 100; beta S = 1)."""
    R = fmpq(20)
    total = arb(0); n = 0
    def seg(path, a, b, depth=0):
        nonlocal total, n
        mid, half = (a + b) / 2, (b - a) / 2
        Z = path(arb(mid) + arb(0, 1) * arb(half)); h = H2(Z, m, st); h0 = H2(path(arb(mid)), m, st); q = h / h0
        if (q.real > 0) and h.is_finite():
            ha, hb = H2(path(arb(a)), m, st), H2(path(arb(b)), m, st); total += (hb / ha).log().imag if (hb / ha).real > 0 else (hb / h0).log().imag - (ha / h0).log().imag; n += 1
        else:
            if depth > 40: raise RuntimeError("no enclosure")
            seg(path, a, mid, depth + 1); seg(path, mid, b, depth + 1)
    pi = arb.pi()
    seg(lambda t: acb(0, t), R, -R)                                          # down the imaginary axis
    seg(lambda t: acb(arb(R) * (pi * t).cos(), arb(R) * (pi * t).sin()), fmpq(-1, 2), fmpq(1, 2))
    return total / (2 * pi), n

sys.setrecursionlimit(10000)
for m in (4, 25, 100):
    st = setup(m); print(f"stages {m}: R0 = {st[4].str(12)}, infected {(100*st[3]).str(10)} %, doses per 52 {(52*st[5]).str(10)}", flush=True)
    for t in (acb("0.3", "0.7"), acb(0, "0.07"), acb("0.01", 3)):                # both forms agree
        assert (H(t, m, st) - Hc(t, m, st)).contains(0) and abs(H(t, m, st) - Hc(t, m, st)) < arb("1e-30")
    w, n = winding(m, st); print("   zeros with Re z > 0 (rigorous winding number):", w.str(8), "segments", n, flush=True)
    if m == 100:
        for s in (1, -1): print("   zero:", newton(acb(arb("0.001176"), s * arb("0.07446")), m, st))

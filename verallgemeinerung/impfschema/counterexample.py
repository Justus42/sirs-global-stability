"""Recalculation of the counterexample to conjecture (b) that the reviewer of pull request 319 found.

Only the parameters are taken from the review (pruefungen/pr-319.md, section 3); the reviewer's programs were not used.
Susceptibility 1/5 up to clock time 1, 1/4 up to 21/10, then 1. Force of infection F = 10. Boosters at random, rate 1/10.

The formulas here do not use the function Z of SATZ.md. Because the susceptibility is a step function and boosters come at a
constant rate r, the model is a small system with delays. x_i = number of people whose clock is in step i (length h_i,
susceptibility s_i, last step unbounded), y = infected, B = people whose clock starts:
  B = gamma y + r sum x_i,                        y' = (beta sum s_i x_i - gamma) y,
  x_i' = J_(i-1) - J_i - (r + s_i beta y) x_i,    J_0 = B,
  J_i(t) = J_(i-1)(t - h_i) exp(-r h_i - s_i beta int_(t-h_i)^t y),   J_last = 0.
Part 1: zero of the linearised system in the limit of short infection, enclosed with interval arithmetic (python-flint).
Part 2: the same linearisation at finite infectious periods (floating point).
Part 3: the nonlinear system itself in time (counterexample.cpp), started very near the equilibrium (disturbance 1e-10).
Part 4: ramps instead of jumps, to see how steep the loss has to be.
Part 5: no boosters at all, same susceptibility and force of infection (floating point; noted by the reviewer).
Part 6: exactly fixed dates that infection does not move, same susceptibility (floating point).
Usage: counterexample.py path_to_compiled_counterexample_cpp
"""
import cmath
import math
import subprocess
import sys

import numpy as np
from flint import acb, arb, fmpq

STEPS = [(fmpq(1), fmpq(1, 5)), (fmpq(11, 10), fmpq(1, 4)), (None, fmpq(1))]
F, R = fmpq(10), fmpq(1, 10)


class Floats:
    exp, conv = staticmethod(cmath.exp), staticmethod(lambda q: int(q.p) / int(q.q) if isinstance(q, fmpq) else q)


class Balls:
    exp, conv = staticmethod(lambda x: x.exp()), staticmethod(lambda q: acb(arb(q)))


def equilibrium(steps, F, r, K):
    """(X_i, J_i, S) per unit of B; S = sum s_i X_i / sum X_i, the susceptible average (1/R0 in the limit)."""
    J, X, out = K.conv(fmpq(1)), [], []
    for h, s in steps:
        rate = K.conv(r) + K.conv(s) * K.conv(F)
        new = J * K.exp(-rate * K.conv(h)) if h is not None else None
        X.append((J - new) / rate if h is not None else J / rate)
        out.append(new)
        J = new
    return X, out


def response(z, steps, F, r, b, K, X, Jout):
    """sum s_i x_i and sum x_i for a perturbation exp(z t) with force of infection +1 and clock starts +b."""
    F, r = K.conv(F), K.conv(r)
    j, sx, tot = b, 0, 0
    for (h, s), Xi, Ji in zip(steps, X, Jout):
        s = K.conv(s)
        rate = z + r + s * F
        if h is not None:
            h = K.conv(h)
            new = j * K.exp(-rate * h) - Ji * s * (1 - K.exp(-z * h)) / z
            x = (j - new - s * Xi) / rate
            j = new
        else:
            x = (j - s * Xi) / rate
        sx, tot = sx + s * x, tot + x
    return sx, tot


def limit_function(z, K, steps=STEPS, F=F, r=R):
    """Short infection: the linearised equation for y becomes sum s_i x_i = 0, with b = S (per unit force)."""
    X, J = equilibrium(steps, F, r, K)
    S = sum((K.conv(s) * x for (_, s), x in zip(steps, X)), K.conv(fmpq(0)))
    # scale: people without infection = sum X (B = 1), so clock starts by infection per unit force = sum s_i X_i
    return response(z, steps, F, r, S, K, X, J)[0]


def finite_function(z, D, steps=STEPS, F=F, r=R):
    """Characteristic function for infectious period D: z eta = F sum s x, eta = 1/beta (force +1), b = gamma eta + r sum x."""
    K = Floats
    X, J = equilibrium(steps, F, r, K)
    Fv, rv = K.conv(F), K.conv(r)
    N = sum(X)
    S = sum(K.conv(s) * x for (_, s), x in zip(steps, X))
    y = Fv * S * D                      # gamma y = F sum s_i X_i
    beta = Fv / y                       # with everything scaled to B = 1
    a0, t0 = response(z, steps, F, r, 0.0, K, X, J)
    a1, t1 = response(z, steps, F, r, 1.0, K, X, J)
    a1, t1 = a1 - a0, t1 - t0           # effect of clock starts alone
    b = (1 / (D * beta) + rv * t0) / (1 - rv * t1)
    return z / beta - Fv * (a0 + b * a1), ((N + y) / S).real


def newton(f, z):
    for _ in range(60):
        h = 1e-6
        d = (f(z + h) - f(z - h)) / (2 * h)
        step = f(z) / d
        z -= step
        if abs(z.real) > 20:                       # left the region of interest
            return complex(-99, 0)
        if abs(step) < 1e-13 * abs(z):
            break
    return z


def smallest_growth(f, box, n=(60, 400)):
    """All zeros in the box reached by Newton from local minima of |f| on a grid; returns them sorted by real part."""
    re, im = np.linspace(box[0], box[1], n[0]), np.linspace(box[2], box[3], n[1])
    v = np.array([[abs(f(complex(a, b))) for b in im] for a in re])
    found = []
    for i in range(n[0]):
        for k in range(1, n[1] - 1):
            w = v[max(i - 1, 0):i + 2, k - 1:k + 2]
            if v[i, k] == w.min():
                z = newton(f, complex(re[i], im[k]))
                if box[0] - .5 < z.real < box[1] and box[2] < z.imag < box[3] and all(abs(z - q) > 1e-6 for q in found):
                    found.append(z)
    return sorted(found, key=lambda q: -q.real)


def certify(center, radius, pieces=400):
    """Enclosure of f on the whole circle, piece by piece. Returns the exact winding number, or None if undecided."""
    c = acb(arb(fmpq(round(center.real * 10**7), 10**7)), arb(fmpq(round(center.imag * 10**7), 10**7)))
    total, first, last = arb(0), None, None
    two_pi = 2 * arb.pi()
    for k in range(pieces):
        mid = arb(fmpq(2 * k + 1, 2 * pieces))
        t = arb(mid.mid(), arb(fmpq(1001, 2000 * pieces)).upper()) * two_pi
        box = limit_function(c + arb(radius) * acb(t.cos(), t.sin()), Balls)
        if box.contains(acb(0)):
            return None
        end = lambda m: limit_function(c + arb(radius) * acb((two_pi * arb(fmpq(m, pieces))).cos(),
                                                              (two_pi * arb(fmpq(m, pieces))).sin()), Balls)
        ratio = end(k + 1) / end(k)
        # the enclosure of the piece divided by its start must stay in the right half plane: then the argument is the principal one
        if not (box / end(k)).real > 0:
            return None
        total += ratio.arg()
    w = total / two_pi
    return w.unique_fmpz()


def ramp(width, n=60):
    """The two jumps replaced by linear rises of the given width, centred at 1 and 2.1 (n small steps each)."""
    out, edge = [], 0.0
    lows = [(1.0, 0.2, 0.25), (2.1, 0.25, 1.0)]
    for at, lo, hi in lows:
        out.append((at - width / 2 - edge, lo))
        for i in range(n):
            out.append((width / n, lo + (hi - lo) * (i + .5) / n))
        edge = at + width / 2
    return out + [(None, 1.0)]


def calendar(M, n, F=10.0):
    """Zero of the transform of k(c) for dates exactly every M (SATZ.md section 5, formula (5)) near the given one.
    n steps per time unit. Clock from infection; u(a,c), n(phi,a) from their integral equations on the grid."""
    N, h = M * n, 1.0 / n
    a = (np.arange(N + 1)) * h
    sig = np.where(a < 1 - h / 2, .2, np.where(a < 2.1 - h / 2, .25, 1.0))
    sig[n], sig[round(2.1 * n)] = .225, .625                      # mean value at the jumps
    Sg = np.concatenate([[0], np.cumsum((sig[1:] + sig[:-1]) / 2) * h])
    E = np.exp(-F * Sg)
    f0 = F * sig * E                                              # density of the next infection after a clock start
    # U(c) = u(0,c): sig E + f0 * U ; i(phi): infections at time phi after the date = f0 + f0 * i
    U, inf = np.zeros(N + 1), np.zeros(N + 1)
    U[0], inf[0] = sig[0], f0[0]
    for m in range(1, N + 1):
        w = f0[m:0:-1]
        den = 1 - h * f0[0] / 2
        U[m] = (sig[m] * E[m] + h * (w @ U[:m]) - h * w[0] * U[0] / 2) / den
        inf[m] = (f0[m] + h * (w @ inf[:m]) - h * w[0] * inf[0] / 2) / den
    # mean susceptibility at c later of everybody infected at phi is U(c); without that infection: the infected are drawn from
    # n(phi,.) sigma. Their later susceptibility W(phi,c) = sum over the previous start s: sig-weighted u(phi-s, c).
    # u(a,c) = sig(a+c)E(a+c)/E(a) + int_0^c f0(a+v)/E(a) U(c-v) dv, and weight n(phi,a) = i(phi-a) E(a) (plus the date itself).
    # so E(a) cancels: q(phi,c) = sum_a w_a sig(a) [ sig E (a+c) + int f0(a+v) U(c-v) dv ].
    k = np.zeros(N + 1)
    cs = np.arange(0, N + 1)
    # summed over phi up to the horizon M - c: P_c(a) = 1 + int_a^{M-c} i(phi-a) dphi = 1 + I(M-c-a)
    I = np.concatenate([[0], np.cumsum((inf[1:] + inf[:-1]) / 2) * h])
    g = sig * E
    for c in cs:
        L = N - c
        if L == 0:
            continue
        w = np.full(L + 1, h)
        w[0] = w[-1] = h / 2
        P = (1 + I[L::-1]) * sig[:L + 1] * w
        first = P @ g[c:c + L + 1]
        # int over v of [sum_a P(a) f0(a+v)] U(c-v)
        size = 2 ** int(np.ceil(np.log2(2 * N + 2)))
        if c == 0:
            second = 0.0
        else:
            corr = np.fft.irfft(np.conj(np.fft.rfft(P, size)) * np.fft.rfft(f0, size), size)[:c + 1] if L >= 1 else 0
            # a + v <= N always holds here because a <= N - c and v <= c
            ww = np.full(c + 1, h)
            ww[0] = ww[-1] = h / 2
            second = (corr * ww) @ U[c::-1]
        k[c] = first + second - (P @ E[:L + 1]) * U[c]

    def khat(z):
        # exact transform of the piecewise linear interpolant
        e = np.exp(-z * a)
        slope = np.diff(k) / h
        return (k[0] - k[-1] * e[-1]) / z + (slope @ (e[:-1] - e[1:])) / z ** 2
    return khat


if __name__ == "__main__":
    print(__doc__.split("Usage")[0])
    f = lambda z: limit_function(z, Floats)
    X, _ = equilibrium(STEPS, F, R, Floats)
    S = sum(Floats.conv(s) * x for (_, s), x in zip(STEPS, X))
    print("Part 1. R0 in the limit of short infection: %.6f" % (sum(X) / S).real)
    zeros = smallest_growth(f, (-0.4, 1.0, 0.3, 60.0))
    print("  zeros with largest real part, 0.3 < Im z < 60:", ", ".join("%.7f%+.7fi" % (z.real, z.imag) for z in zeros[:4]))
    z0 = zeros[0]
    print("  winding number of the limit function on the circle of radius 1/200 around %.7f%+.7fi, interval arithmetic: %s"
          % (z0.real, z0.imag, certify(z0, fmpq(1, 200))))
    print("  smallest real part on that circle: %.4f, so the enclosed zero has Re z > 0" % (z0.real - .005))
    print("\nPart 2 and 3. infectious period D | R0 | zero near that of part 1 | two fastest growing zeros | nonlinear system")
    print("  (The fast growing zeros with larger Im z come from the jumps of the susceptibility and need not survive smoothing.)")
    for D, dt in ((1 / 300, 1e-4), (1 / 1000, 5e-5), (1 / 3000, 2e-5), (1 / 10000, 1e-5), (1e-5, None), (1e-7, None)):
        g = lambda z: finite_function(z, D)[0]
        R0 = finite_function(1j, D)[1]
        top = min(1.5 * math.sqrt(10 * R0 / D), 2500)
        cand = smallest_growth(g, (-.4, 2, .3, top), (21, int(top * 8)))[:2]
        slow = min((newton(g, z0 + d) for d in (0, -.3, .3, -.6)), key=lambda q: abs(q - z0))
        sim = ""
        if dt:
            o = subprocess.run([sys.argv[1], repr(D), repr(dt)], capture_output=True, text=True, check=True).stdout.split()
            sim = "%+.4f, angular frequency %.3f (step %g)" % (float(o[0]), float(o[1]), dt)
        print("  %-8.3g | %.4f | %+.4f%+.3fi | %s | %s" % (D, R0, slow.real, slow.imag, "  ".join("%+.4f%+.3fi" % (q.real, q.imag) for q in cand), sim), flush=True)
    print("\nPart 4. width of the two rises | zero followed from the jump case (limit of short infection)")
    z = z0
    for w in (.01, .05, .1, .15, .2, .3, .4):
        st = ramp(w)
        z = newton(lambda q: limit_function(q, Floats, st, 10.0, 0.1), z)
        print("  %.2f | %+.5f%+.4fi" % (w, z.real, z.imag))
    free = lambda z: limit_function(z, Floats, r=fmpq(0))
    X, _ = equilibrium(STEPS, F, fmpq(0), Floats)
    S = sum(Floats.conv(s) * x for (_, s), x in zip(STEPS, X))
    z = newton(free, z0)
    print("\nPart 5. no boosters: R0 %.4f, zero %+.4f%+.4fi" % ((sum(X) / S).real, z.real, z.imag))
    print("\nPart 6. dates exactly every M | zero, 100, 200, 400 grid steps per time unit")
    for M in (4, 6, 8, 12):
        row = []
        for n in (100, 200, 400):
            kh = calendar(M, n)
            row.append(max((newton(kh, complex(0, b)) for b in (5.8, 6.1, 6.4)), key=lambda q: q.real if abs(q.imag - 6.1) < .7 else -9))
        print("  %2d | " % M + "   ".join("%+.4f%+.4fi" % (q.real, q.imag) for q in row), flush=True)

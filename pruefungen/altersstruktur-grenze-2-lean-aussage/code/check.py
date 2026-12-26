"""Can SharpTheorem be satisfied? Own program, high precision, no error bounds: a hint, not a proof.

Shares s, i, r = 1 - s - i of one cohort, delta = w, gamma = c*w at every age, force b(a)*J.
b is constant on six stages and positive everywhere: pulse, pause, strong pulse, long pause, weak pulse, end.
Only the last stage is infectious, there the survival falls linearly to 0 (mu = 1/(omega - a)).
Every stage is solved exactly (exponential of a 2x2 matrix), the last integral too.
Phi(J) = (1/J) * integral of infectivity * survival * i. Equilibria with infection: Phi(J) = 1. R0 = Phi(0+).
"""
from mpmath import mp, mpf, mpc, matrix, exp, sqrt, cosh, sinh, log, eye, nstr

def flow(M, t):
    m = (M[0,0] + M[1,1]) / 2
    q = sqrt(mpc(m*m - (M[0,0]*M[1,1] - M[0,1]*M[1,0])))
    f = t if q == 0 else sinh(q*t)/q
    return exp(m*t) * (cosh(q*t)*eye(2) + f*(M - m*eye(2)))

def inv(M):
    d = M[0,0]*M[1,1] - M[0,1]*M[1,0]
    return matrix([[M[1,1], -M[0,1]], [-M[1,0], M[0,0]]]) / d

def phi(J, stages, w, g):
    x = matrix([1, 0])
    for k, (length, b) in enumerate(stages):
        lam = b*J
        M = matrix([[-lam - w, -w], [lam, -g]])
        N = inv(M)
        rest = -(N * matrix([w, 0]))
        E = flow(M, length)
        if k == len(stages) - 1:
            K = -N + (E - eye(2))*N*N/length
            return ((K*(x - rest))[1].real + rest[1].real*length/2) / J
        x = rest + E*(x - rest)
        x = matrix([x[0].real, x[1].real])

def r0(stages, g):
    i = mpf(0)
    for k, (length, b) in enumerate(stages):
        if k == len(stages) - 1:
            return b/g*length/2 + (i - b/g)*(1/g + (exp(-g*length) - 1)/(g*g*length))
        i = b/g + (i - b/g)*exp(-g*length)

def example(c, t, w=mpf(1), z2=30):
    c = mpf(c); g = c*w; u = 1/w
    mp.dps = int(4*t/2.3) + 60
    low = exp(-3*mpf(t))/10**6
    def stages(z3):
        p = 1/(20*c)
        return [(p*u, 1/(p*u)), (min(mpf(1), 5/c)*u, low*w), (p*u, z2/(p*u)), (t*u, low*w), (p*u, z3/(p*u)), (p*u, low*w)]
    best = None
    # strength of the last pulse: the loss of susceptibles by doubling the pressure is of the order e^-t
    for k in range(-24, 9):
        st = stages(exp(-mpf(t)) * mpf(2)**(mpf(k)/2))
        v = phi(mpf(2), st, w, g)/phi(mpf(1), st, w, g) - 1
        if best is None or v > best[0]:
            best = (v, st)
    return best

def report(c, t, w=mpf(1)):
    v, st = example(c, t, w)
    g = mpf(c)*w
    omega = sum(l for l, _ in st)
    print(f"c={c} delta={nstr(w,4)} omega={nstr(omega,6)} omega*delta={nstr(omega*w,6)}: Phi(2)/Phi(1)-1 = {nstr(v,4)}", end="")
    if v <= 0:
        print("  no rise"); return
    level = (phi(mpf(1), st, w, g) + phi(mpf(2), st, w, g))/2
    signs = [phi(mpf(2)**(mpf(k)/2), st, w, g) > level for k in range(-int(8*t)-40, 60)]
    n = sum(a != b for a, b in zip(signs, signs[1:]))
    print(f"  R0-1 = {nstr(r0(st, g)/level - 1, 4)}  crossings of 1: {n}  smallest susceptibility {nstr(min(b for _, b in st),3)}")

if __name__ == "__main__":
    print("control, no rise expected (c <= 2 is proved in Lean):")
    for c, t in (("1", 20), ("1.9", 60), ("2", 20), ("2", 100)):
        report(c, t)
    print("above 2:")
    for c, t in (("100", 4), ("10", 4), ("4", 6), ("2.5", 16), ("2.1", 80), ("2.05", 160)):
        report(c, t)
    print("same example, maximal age kept at 10 by a larger delta:")
    for c, t in (("4", 6), ("2.5", 16), ("2.1", 80)):
        report(c, t, w=(t + 1 + mpf(3)/(20*mpf(c)))/10)
    print("the pause must be long enough:")
    for t in (2, 5, 10, 20, 40, 60):
        report("2.1", t)

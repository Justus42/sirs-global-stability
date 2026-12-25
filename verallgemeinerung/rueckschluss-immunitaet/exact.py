"""Exact-data checks for the SIRS model with annually periodic beta(t) (time unit: year).

S' = -beta S I + delta R,  I' = beta S I - gamma I,  R = 1 - S - I.
Given I and the incidence, every other waning rate d has its own S_d and beta_d.
The question is for which d the reconstructed beta_d is 1-periodic.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize_scalar

N = 400  # grid points per year


def beta(t, p):
    return p["R0"] * p["g"] * (1 + p["a"] * np.cos(2 * np.pi * t))


def rhs(t, u, p):
    s, li = u
    i = np.exp(li)
    b = beta(t, p)
    return [-b * s * i + p["d"] * (1 - s - i), b * s - p["g"]]


def simulate(p, u0, years):
    t = np.linspace(0, years, years * N + 1)
    r = solve_ivp(rhs, (0, years), [u0[0], np.log(u0[1])], t_eval=t, args=(p,),
                  method="LSODA", rtol=1e-11, atol=1e-13, max_step=0.02)
    assert r.success
    return t, r.y[0], np.exp(r.y[1])


def forced_linear(t, f, d, r0):
    """R' = f - d R on the grid, exact for piecewise cubic f (Gauss points by interpolation)."""
    from scipy.interpolate import CubicSpline
    dt = t[1] - t[0]
    cs = CubicSpline(t, f)
    x, w = np.polynomial.legendre.leggauss(4)
    inc = sum(wi / 2 * dt * np.exp(-d * dt * (1 - (xi + 1) / 2)) * cs(t[:-1] + dt * (xi + 1) / 2)
              for xi, wi in zip(x, w))
    out = np.empty_like(t)
    out[0] = r0
    e = np.exp(-d * dt)
    for k in range(len(inc)):
        out[k + 1] = out[k] * e + inc[k]
    return out


def defect(t, I, inc, g, d, scale=1.0):
    """Smallest relative non-periodicity of beta_d over the free initial value R_d(0).

    log beta_d(t+1) - log beta_d(t), root mean square. scale = assumed / true number of infections.
    """
    I1 = scale * I
    base = forced_linear(t, g * I1, d, 0.0)
    decay = np.exp(-d * t)

    def value(r0):
        s = 1 - I1 - base - r0 * decay
        if s.min() <= 1e-6:
            return 10 + max(0, -s.min())
        lb = np.log(inc * scale / (s * I1))
        return np.sqrt(np.mean((lb[N:] - lb[:-N]) ** 2))

    grid = np.linspace(0, 1, 201)
    v = [value(r) for r in grid]
    k = int(np.argmin(v))
    r = minimize_scalar(value, bounds=(grid[max(k - 1, 0)], grid[min(k + 1, 200)]), method="bounded",
                        options={"xatol": 1e-13})
    return (r.fun, r.x) if r.fun < v[k] else (v[k], grid[k])


def ranks(S, I, years):
    """Smallest and largest third singular value of the matrix with rows (S, S I / mean I, 1 - I) over the years."""
    out = []
    for j in range(N):
        s, i = S[j::N][:years], I[j::N][:years]
        m = np.c_[s, s * i / I.mean(), 1 - i]
        sv = np.linalg.svd(m, compute_uv=False)
        out.append(sv / sv[0])
    return np.array(out)


def report(name, p, u0, years, burn=0, ds=()):
    if burn:
        _, s, i = simulate(p, u0, burn)
        u0 = (s[-1], i[-1])
    t, S, I = simulate(p, u0, years)
    inc = beta(t, p) * S * I
    print(f"\n== {name}: R0={p['R0']}, amplitude={p['a']}, 1/gamma={365/p['g']:.0f} d, immunity 1/delta={1/p['d']:.1f} y, {years} years")
    print("   infections per year:", np.round([np.trapezoid(inc[k*N:(k+1)*N+1], t[k*N:(k+1)*N+1]) for k in range(years)], 4))
    print("   year-to-year change of state, max |I(t+1)-I(t)|/max I = %.1e" % (np.abs(I[N:] - I[:-N]).max() / I.max()))
    if years >= 3:
        sv = ranks(S, I, years)
        print("   singular values of (S,SI,1-I) over the years, best phase: 1, %.1e, %.1e" % tuple(sv[np.argmax(sv[:, 2])][1:]))
    for d in ds:
        v, r0 = defect(t, I, inc, p["g"], d)
        print(f"   assumed immunity {1/d:7.3f} y: non-periodicity of beta {v:.2e}" + ("  (S<=0, impossible)" if v >= 10 else ""))
    return t, S, I, inc


if __name__ == "__main__":
    g = 365 / 7
    imm = [0.25, 0.5, 0.75, 0.9, 0.99, 1.0, 1.01, 1.1, 1.25, 1.5, 2.0, 4.0]
    pb = dict(R0=5.0, a=0.2, g=365 / 14, d=0.1)
    report("C biennial attractor", pb, (0.24, 1e-3), 6, burn=300, ds=[1 / x for x in (2, 5, 8, 9.5, 9.9, 10, 10.1, 10.5, 12, 15)])
    t, S, I, inc = report("C again", pb, (0.24, 1e-3), 4, burn=300)
    print("   reporting rate also unknown (assumed infections = c * true), best c per assumed immunity:")
    for x in (3, 6, 9, 9.9, 10, 10.1, 11, 14, 20, 40):
        cs = np.linspace(0.2, 1.8, 65)
        k = min(cs, key=lambda c: defect(t, I, inc, pb["g"], 1 / x, c)[0])
        r = minimize_scalar(lambda c: defect(t, I, inc, pb["g"], 1 / x, c)[0], bounds=(k - .025, k + .025),
                            method="bounded", options={"xatol": 1e-9})
        print(f"   immunity {x:5.1f} y, c={r.x:.4f}: {r.fun:.2e}")
    p = dict(R0=2.0, a=0.1, g=g, d=1.0)
    report("A annual attractor", p, (0.6, 0.01), 6, burn=300, ds=[1 / x for x in imm])
    t, S, I, inc = report("B after introduction", p, (0.999, 0.001), 6, ds=[1 / x for x in imm])
    print("   reporting rate also unknown (assumed infections = c * true), best c per assumed immunity:")
    for x in imm:
        r = minimize_scalar(lambda c: defect(t, I, inc, g, 1 / x, c)[0], bounds=(0.3, 1.6), method="bounded",
                            options={"xatol": 1e-7})
        cs = np.linspace(0.3, 1.6, 27)
        k = min(cs, key=lambda c: defect(t, I, inc, g, 1 / x, c)[0])
        r2 = minimize_scalar(lambda c: defect(t, I, inc, g, 1 / x, c)[0], bounds=(k - .05, k + .05), method="bounded",
                             options={"xatol": 1e-9})
        r = min(r, r2, key=lambda q: q.fun)
        print(f"   immunity {x:5.2f} y, c={r.x:.4f}: {r.fun:.2e}")

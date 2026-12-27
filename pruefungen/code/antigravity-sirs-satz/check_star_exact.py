"""Quadrature-clean verification of (*) and Lemma 2 (eliminating left-endpoint bias).

Uses:
1. Exact analytical Dirac-pulse trains for SIRS(c, d), Gamma(2, 1), Gamma(3, 1) (positive control),
   Gamma(6, 1) (positive control), and Uniform(0, 1) P(t) = max(1 - t, 0).
   For a periodic Dirac train J(t) = sum_{k=0}^{m-1} a_k delta(t - t_k) (mod tau),
   S(t) is smooth between pulses, and at a pulse t_k where S jumps from S(t_k-) down to S(t_k+),
   the mean of J/S over the pulse (via smoothing) is EXACTLY a_k * (ln S(t_k-) - ln S(t_k+)) / (S(t_k-) - S(t_k+))!
   (Since S' = -J + r, during an infinitesimal pulse dS = -J dt, so int J/S dt = int -dS/S = ln(S_-) - ln(S_+).)
2. High-order midpoint/Gauss quadrature on smooth periodic J for SIRS(c, d), Gamma(1.5), Gamma(2.0),
   and Gamma(3.0) (positive control).

All calculations are floating point (math/cmath).
"""

import cmath
import math
import random


# ---------------------------------------------------------------------------
# 1. Exact periodic Dirac pulse train evaluator
# ---------------------------------------------------------------------------

def make_P_and_f(kind, params):
    if kind == "sirs":
        c, d = params
        T = 1.0 / c + 1.0 / d
        if abs(c - d) > 1e-12:
            def P(u):
                return (c * math.exp(-d * u) - d * math.exp(-c * u)) / (c - d)
        else:
            def P(u):
                return (1.0 + c * u) * math.exp(-c * u)
        return P, T
    elif kind == "gamma_int":
        k, theta = params
        T = k * theta
        def P(u):
            x = u / theta
            term = 1.0
            s = 1.0
            for j in range(1, k):
                term *= x / j
                s += term
            return math.exp(-x) * s
        return P, T
    elif kind == "uniform1":
        def P(u):
            return 1.0 - u if u < 1.0 else 0.0
        return P, 0.5
    elif kind == "ex3":
        c, w1, g1, g2 = params
        w2 = 1.0 - w1
        T = 1.0 / c + w1 / g1 + w2 / g2
        # P(u) = P(I + D > u) = w1 * P(Exp(c)+Exp(g1) > u) + w2 * P(Exp(c)+Exp(g2) > u)
        def p2(g, u):
            if abs(c - g) > 1e-12:
                return (c * math.exp(-g * u) - g * math.exp(-c * u)) / (c - g)
            return (1.0 + c * u) * math.exp(-c * u)
        def P(u):
            return w1 * p2(g1, u) + w2 * p2(g2, u)
        return P, T
    raise ValueError(kind)


def eval_dirac_train(P, tau, amps, phases, n_quad=128):
    """Evaluate (*) exactly for periodic Dirac train J = sum a_k delta(t - phases[k]*tau).
    Assumes phases are sorted in [0, 1).
    Returns a function gap(min_S_target) -> (gap, actual_min_S).
    """
    m = len(amps)
    # Periodic kernel P_per(u) = sum_{n=0}^{inf} P(u + n*tau) for u in [0, tau)
    # Truncate when P(u + n*tau) < 1e-14
    def P_per(u):
        u = u % tau
        s = 0.0
        n = 0
        while True:
            val = P(u + n * tau)
            s += val
            if val < 1e-14 and n > 2:
                break
            n += 1
            if n > 2000:
                break
        return s

    def P_per_plus(u):
        # Right limit at 0 is P(0+) + sum_{n>=1} P(n*tau)
        return P_per(u)

    def P_per_minus(u):
        # Left limit at 0 is sum_{n>=1} P(n*tau) = P_per(0) - 1.0 (since P(0+)=1)
        if abs(u % tau) < 1e-15:
            return P_per(0.0) - 1.0
        return P_per(u)

    # Compute Z_k^- = Z(t_k^-) and Z_k^+ = Z(t_k^+) = Z_k^- + a_k
    Z_plus = [0.0] * m
    Z_minus = [0.0] * m
    for k in range(m):
        tk = phases[k] * tau
        zm = 0.0
        for j in range(m):
            tj = phases[j] * tau
            du = (tk - tj) % tau
            if j == k:
                zm += amps[j] * P_per_minus(0.0)
            else:
                zm += amps[j] * P_per(du)
        Z_minus[k] = zm
        Z_plus[k] = zm + amps[k]

    max_Z = max(Z_plus)
    # Precompute Z on Gauss/midpoint subgrid between consecutive pulses for ln S integral
    # Using midpoint rule with n_sub points per interval (smooth between pulses!)
    edges = [p * tau for p in phases] + [tau + phases[0] * tau]
    n_sub = max(16, n_quad // m)
    Z_grid = []
    w_grid = []
    for k in range(m):
        a = edges[k]
        b = edges[k + 1]
        if b - a <= 1e-14:
            continue
        h = (b - a) / n_sub
        for s in range(n_sub):
            t = a + (s + 0.5) * h
            zv = 0.0
            for j in range(m):
                zv += amps[j] * P_per(t - phases[j] * tau)
            Z_grid.append(zv)
            w_grid.append(h / tau)

    sum_a = sum(amps)

    def gap(min_S):
        sc = (1.0 - min_S) / max_Z
        sum_JS = 0.0
        for k in range(m):
            s_minus = 1.0 - sc * Z_minus[k]
            s_plus = 1.0 - sc * Z_plus[k]
            ak = sc * amps[k]
            if s_plus <= 0.0 or s_minus <= 0.0:
                return None
            if abs(s_minus - s_plus) > 1e-14:
                sum_JS += math.log(s_minus / s_plus)
            else:
                sum_JS += ak / s_plus
        mean_JS = sum_JS / tau
        mean_J = sc * sum_a / tau
        mean_lnS = 0.0
        for zv, w in zip(Z_grid, w_grid):
            sv = 1.0 - sc * zv
            if sv <= 0.0:
                return None
            mean_lnS += w * math.log(sv)
        return (mean_JS * math.exp(mean_lnS) - mean_J) / mean_J

    return gap


def search_dirac(name, kind, params, n_trials=500, seed=7):
    P, T = make_P_and_f(kind, params)
    rng = random.Random(seed)
    worst = float("inf")
    worst_info = None
    min_S_levels = [0.2, 0.05, 0.01, 1e-3, 1e-4, 1e-6]
    for trial in range(n_trials):
        m = rng.choice([1, 2, 3, 4])
        tau = T * 10.0 ** rng.uniform(-0.8, 1.2)
        if m == 1:
            phases = [0.0]
            amps = [1.0]
        else:
            phases = sorted([0.0] + [rng.uniform(0.01, 0.99) for _ in range(m - 1)])
            amps = [10.0 ** rng.uniform(-2.5, 0.0) for _ in range(m)]
            amps[0] = 1.0
        g_fn = eval_dirac_train(P, tau, amps, phases, n_quad=192)
        for ms in min_S_levels:
            val = g_fn(ms)
            if val is not None and val < worst:
                worst = val
                worst_info = (m, round(tau, 4), ms, [round(x, 3) for x in amps], [round(x, 3) for x in phases])
    print(f"  {name:26s} | min(*) = {worst:+.6e} | {worst_info}")
    return worst


def smooth_sirs_exact_check():
    print("\n=== 2. Exact high-order quadrature for smooth SIRS(1,1) and SIRS(1,0.05) ===")
    # Use Fourier series with very high N=1024 on smooth profiles (exact to ~1e-12!)
    import sys
    sys.path.append("pruefungen/code/antigravity-sirs-satz")
    from check_block_b import rfft_convolve_pair, laplace_f_sirs, laplace_f_gamma, star_gap, lemma2_min_step
    rng = random.Random(2026)
    for name, fhat, T in [
        ("PC: Gamma(3,1)", laplace_f_gamma(3.0), 3.0),
        ("SIRS(1,1)", laplace_f_sirs(1.0, 1.0), 2.0),
        ("SIRS(1,0.05)", laplace_f_sirs(1.0, 0.05), 21.0),
        ("Gamma(1.5,1)", laplace_f_gamma(1.5), 1.5),
        ("Gamma(2.0,1)", laplace_f_gamma(2.0), 2.0),
    ]:
        worst_s = float("inf")
        worst_l = float("inf")
        N = 1024
        for _ in range(120):
            period = T * 10.0 ** rng.uniform(-0.6, 1.0)
            K = rng.randint(1, 5)
            coeffs = [(k, rng.gauss(0.0, 1.0 / (k * k)), rng.uniform(0.0, 2.0 * math.pi)) for k in range(1, K + 1)]
            beta = rng.uniform(0.5, 4.0)
            vals = [sum(a * math.cos(2.0 * math.pi * k * (i / N) + ph) for k, a, ph in coeffs) for i in range(N)]
            mx = max(vals)
            J = [math.exp(beta * (v - mx)) for v in vals]
            Z, r = rfft_convolve_pair(J, fhat, T, period)
            mz = max(Z)
            inv = 1.0 / mz
            l2 = lemma2_min_step([z * inv for z in Z], [rv * inv for rv in r], T)
            worst_l = min(worst_l, l2)
            for ms in [0.2, 0.05, 0.01, 1e-3, 1e-5]:
                g = star_gap(Z, J, (1.0 - ms) / mz)
                if g is not None and g < worst_s:
                    worst_s = g
        print(f"  {name:18s} | smooth N=1024: min(*) = {worst_s:+.6e}, minL2 = {worst_l:+.6e}")


if __name__ == "__main__":
    print("=== 1. Exact periodic Dirac pulse train search for (*) ===")
    print("  [Positive controls]")
    g3 = search_dirac("PC: Gamma(3,1)", "gamma_int", (3, 1.0), n_trials=400, seed=1)
    g6 = search_dirac("PC: Gamma(6,1)", "gamma_int", (6, 1.0), n_trials=400, seed=2)
    assert g3 < -1e-4 or g6 < -1e-4, "Dirac positive control failed!"

    print("  [Under (C)]")
    search_dirac("SIRS(1,1)", "sirs", (1.0, 1.0), n_trials=500, seed=10)
    search_dirac("SIRS(1,0.05)", "sirs", (1.0, 0.05), n_trials=500, seed=11)
    search_dirac("SIRS(20,1)", "sirs", (20.0, 1.0), n_trials=500, seed=12)
    search_dirac("Gamma(2,1)", "gamma_int", (2, 1.0), n_trials=500, seed=13)
    search_dirac("Ex3 c=p=1.6 (bnd)", "ex3", (1.6, 0.5, 1.0, 4.0), n_trials=500, seed=14)

    print("  [Outside (C)]")
    search_dirac("Ex3 c=5>p=1.6", "ex3", (5.0, 0.5, 1.0, 4.0), n_trials=500, seed=15)
    search_dirac("Ex3 c=1,p=0.913", "ex3", (1.0, 0.95, 0.05, 10.0), n_trials=500, seed=16)
    search_dirac("Uniform(0,1) P=(1-t)+", "uniform1", (), n_trials=500, seed=17)
    search_dirac("Gamma(4,1)", "gamma_int", (4, 1.0), n_trials=400, seed=18)

    smooth_sirs_exact_check()

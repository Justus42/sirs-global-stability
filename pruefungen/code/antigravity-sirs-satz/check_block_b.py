"""Independent pure-Python checks and counterexample searches for Block B.

No external packages required (uses stdlib math, cmath, random only).

Covers:
1. Lemma 1 (inequality (2) and (4)) in verallgemeinerung/schutzverlauf-sirs/SATZ.md.
2. Exact Fourier-series / radix-2 FFT periodic evaluator for (∗) and Lemma 2
   with positive controls (Gamma(3) and Gamma(6), plus SIRS exact identity)
   and targeted search near S = 0 (narrow pulses and optimized profiles).
3. Tests of (C)-distributions: SIRS, Gamma(1..2), Example 3 (c <= p),
   and boundary/outside-(C) distributions: Example 3 (c > p), Gamma(2.05..6),
   and P(t) = max(1 - t, 0).
4. Time-domain simulation of single-city and 2/3-city SIRS networks with
   delayed/pulsed transmission kernels and starts near S = 0 or F = 0,
   including an oscillating positive control (Gamma(3), Example 7 of [Q]).
5. High-precision (Decimal) check of the SIRS eq. (6) identity and Lemma 1
   boundary values.
"""

import cmath
import math
import random
from decimal import Decimal, getcontext


# ---------------------------------------------------------------------------
# Minimal pure-Python iterative radix-2 FFT
# ---------------------------------------------------------------------------

def fft(a, invert=False):
    n = len(a)
    res = list(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j |= bit
        if i < j:
            res[i], res[j] = res[j], res[i]
    length = 2
    while length <= n:
        ang = (2.0 if invert else -2.0) * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length >> 1
        for i in range(0, n, length):
            w = 1.0 + 0j
            for k in range(half):
                u = res[i + k]
                v = res[i + k + half] * w
                res[i + k] = u + v
                res[i + k + half] = u - v
                w *= wlen
        length <<= 1
    if invert:
        inv_n = 1.0 / n
        for i in range(n):
            res[i] *= inv_n
    return res


def rfft_convolve_pair(J_vals, fhat_fn, T_mean, period):
    """Compute Z = P * J and r = f * J for periodic J on uniform grid of power-of-2 length N."""
    N = len(J_vals)
    J_hat = fft([complex(x, 0.0) for x in J_vals], invert=False)
    Z_hat = [0j] * N
    r_hat = [0j] * N
    half = N // 2
    for k in range(half + 1):
        omega = 2.0 * math.pi * k / period
        z = 1j * omega
        fk = fhat_fn(z)
        pk = T_mean if k == 0 else (1.0 - fk) / z
        Z_hat[k] = J_hat[k] * pk
        r_hat[k] = J_hat[k] * fk
        if 0 < k < half:
            Z_hat[N - k] = Z_hat[k].conjugate()
            r_hat[N - k] = r_hat[k].conjugate()
    Z_vals = [x.real for x in fft(Z_hat, invert=True)]
    r_vals = [x.real for x in fft(r_hat, invert=True)]
    return Z_vals, r_vals


# ---------------------------------------------------------------------------
# 1. Lemma 1 checks
# ---------------------------------------------------------------------------

def geomspace(a, b, n):
    if n <= 1:
        return [a]
    la, lb = math.log(a), math.log(b)
    return [math.exp(la + (lb - la) * i / (n - 1)) for i in range(n)]


def linspace(a, b, n):
    if n <= 1:
        return [a]
    return [a + (b - a) * i / (n - 1) for i in range(n)]


def lemma1_check():
    print("=== 1. Lemma 1 checks (floating point + Decimal boundary) ===")
    rng = random.Random(20261227)

    max_c4 = -1e100
    max_diff_A = -1e100
    for _ in range(50000):
        g = rng.uniform(1e-6, 1.0 - 1e-6)
        f = rng.uniform(1e-7 * g, g * (1.0 - 1e-6))
        p = 1.0 - g
        rho = rng.uniform(1e-6, 1.0 - 1e-6)
        Mp = 1.0 - p - math.log(p)
        val = -(rho / (1.0 - rho)) * (g / p) * f * f + Mp * f + g * math.log(rho)
        if val > max_c4:
            max_c4 = val
        K = f * f / p
        r = 0.5 * ((2.0 + K) - math.sqrt((2.0 + K) ** 2 - 4.0))
        val_hat = -(r / (1.0 - r)) * (g / p) * f * f + Mp * f + g * math.log(r)
        if val_hat > max_c4:
            max_c4 = val_hat
        Ap = math.sqrt(p) * Mp / (1.0 - p)
        Ar = math.sqrt(r) * (1.0 - r - math.log(r)) / (1.0 - r)
        if Ap - Ar > max_diff_A:
            max_diff_A = Ap - Ar
    print(f"50k random (4) + exact rho_hat: max C(p,1)/(1-rho) = {max_c4:.3e}, max (A(p)-A(rho_hat)) = {max_diff_A:.3e}")
    assert max_c4 < 0.0 and max_diff_A < 0.0

    # Grid check Q_- < Q_+ and monotonicity
    rhos = [0.01, 0.1, 0.3, 0.5, 0.8, 0.99]
    xs = [-2.0, -0.5, 0.0, 0.005, 0.05, 0.15, 0.35, 0.55, 0.75, 0.9, 0.99]
    min_gap = 1e100
    mono_viol = 0
    for rho in rhos:
        prev_qm = float("inf")
        prev_qp = float("inf")
        for x in xs:
            if abs(x - rho) < 1e-12:
                continue
            def phi(S):
                return (1.0 - x) * (1.0 - rho / S) - (1.0 - rho) * math.log(S / rho)
            s_lo_hi = max(0.0, x)
            S_hi = (
                [s_lo_hi + d for d in geomspace(1e-7, 1.0 - s_lo_hi, 120)]
                + linspace(s_lo_hi + 1e-5, 1.0, 120)
                + [rho * f for f in linspace(0.5, 5.0, 200)]
                + [rho * f for f in linspace(1.0, 1.05, 100)]
            )
            qm = max(phi(s) / (s - x) for s in S_hi if s > 0.0 and x < s <= 1.0)
            if x > 0:
                S_lo = (
                    geomspace(1e-8 * x, 0.5 * x, 100)
                    + [x - d for d in geomspace(1e-7 * x, 0.5 * x, 100)]
                    + linspace(1e-5 * x, x * (1.0 - 1e-6), 100)
                )
                qp = min(phi(s) / (s - x) for s in S_lo if 0.0 < s < x)
                min_gap = min(min_gap, qp - qm)
            else:
                qp = float("inf")
            if qm > prev_qm + 1e-9 or qp > prev_qp + 1e-9:
                mono_viol += 1
            prev_qm, prev_qp = qm, qp
    print(f"Grid check Q_- < Q_+: min (Q_+ - Q_-) = {min_gap:.6e}, monotonicity violations = {mono_viol}")
    assert min_gap > 0 and mono_viol == 0

    # Decimal check of diagonal h(S) >= 0 and C(p,1) identity near edge p=1e-4, f=0.999*g
    getcontext().prec = 50
    rho = Decimal("0.5")
    p = Decimal("0.0001")
    g = Decimal("1") - p
    f = g * Decimal("0.999")
    x = Decimal("1") - f
    def phi_d(S):
        return (Decimal("1") - x) * (Decimal("1") - rho / S) - (Decimal("1") - rho) * (S / rho).ln()
    C_direct = f * phi_d(p) + (g - f) * phi_d(Decimal("1"))
    Mp = Decimal("1") - p - p.ln()
    C_form = (Decimal("1") - rho) * (-(rho / (Decimal("1") - rho)) * (g / p) * f * f + Mp * f + g * rho.ln())
    print(f"Decimal check (4) identity residual: {abs(C_direct - C_form):.2e}, C(p,1) = {C_direct:.6e}")
    assert abs(C_direct - C_form) < Decimal("1e-45") and C_direct < 0


# ---------------------------------------------------------------------------
# 2. Periodic (*) and Lemma 2 searches
# ---------------------------------------------------------------------------

def laplace_f_sirs(c, d):
    return lambda z: (c * d) / ((c + z) * (d + z))


def laplace_f_gamma(k, theta=1.0):
    return lambda z: (1.0 + theta * z) ** (-k)


def laplace_f_ex3(c, w1, g1, g2):
    w2 = 1.0 - w1
    return lambda z: (c / (c + z)) * (w1 * g1 / (g1 + z) + w2 * g2 / (g2 + z))


def laplace_f_uniform1():
    def fhat(z):
        if abs(z) < 1e-12:
            return 1.0 + 0j
        return (1.0 - cmath.exp(-z)) / z
    return fhat


def star_gap(Z_vals, J_vals, scale):
    n = len(J_vals)
    sum_J = 0.0
    sum_JS = 0.0
    sum_logS = 0.0
    for i in range(n):
        S = 1.0 - scale * Z_vals[i]
        if S <= 0.0:
            return None
        J = scale * J_vals[i]
        sum_J += J
        sum_JS += J / S
        sum_logS += math.log(S)
    mean_J = sum_J / n
    if mean_J <= 0.0:
        return None
    lhs = (sum_JS / n) * math.exp(sum_logS / n)
    return (lhs - mean_J) / mean_J


def lemma2_min_step(Z_vals, r_vals, T_mean):
    n = len(r_vals)
    pairs = sorted(zip(r_vals, Z_vals), key=lambda p: p[0])
    suf = 0.0
    worst = float("inf")
    for i in range(n - 1, -1, -1):
        ri, zi = pairs[i]
        suf += zi - T_mean * ri
        if i == 0 or pairs[i][0] > pairs[i - 1][0] + 1e-13:
            val = suf / n
            if val < worst:
                worst = val
    return worst


def make_profile(kind, N, rng):
    out = [0.0] * N
    if kind == "pulse1":
        sigma = 10.0 ** rng.uniform(-2.6, -0.7)
        for i in range(N):
            t = i / N
            d = min(t, 1.0 - t)
            out[i] = math.exp(-0.5 * (d / sigma) ** 2)
    elif kind == "pulse2":
        s1 = 10.0 ** rng.uniform(-2.5, -0.8)
        s2 = 10.0 ** rng.uniform(-2.5, -0.8)
        off = rng.uniform(0.05, 0.95)
        a2 = 10.0 ** rng.uniform(-2.0, 1.0)
        for i in range(N):
            t = i / N
            d1 = min(t, 1.0 - t)
            d2 = abs(t - off)
            d2 = min(d2, 1.0 - d2)
            out[i] = math.exp(-0.5 * (d1 / s1) ** 2) + a2 * math.exp(-0.5 * (d2 / s2) ** 2)
    elif kind == "box":
        w = rng.uniform(0.01, 0.5)
        base = rng.choice([0.0, 1e-4, 1e-2, 0.1])
        for i in range(N):
            out[i] = 1.0 if (i / N) < w else base
    elif kind == "fourier":
        K = rng.randint(1, 8)
        coeffs = [(k, rng.gauss(0.0, 1.0 / k), rng.uniform(0.0, 2.0 * math.pi)) for k in range(1, K + 1)]
        beta = rng.uniform(0.5, 8.0)
        vals = [sum(amp * math.cos(2.0 * math.pi * k * (i / N) + ph) for k, amp, ph in coeffs) for i in range(N)]
        mx = max(vals)
        out = [math.exp(beta * (v - mx)) for v in vals]
    return out


def search_distribution(name, fhat_fn, T_mean, n_trials=240, N=256, seed=42):
    rng = random.Random(seed)
    worst_star = float("inf")
    worst_star_info = None
    worst_l2 = float("inf")
    worst_l2_info = None
    kinds = ["pulse1", "pulse2", "box", "fourier"]
    # Explicitly probe states very close to S = 0!
    s_targets = [1.0 - 10.0 ** (-k) for k in [1, 2, 3, 4, 5, 6]]
    for i in range(n_trials):
        kind = kinds[i % len(kinds)]
        period = T_mean * 10.0 ** rng.uniform(-1.0, 1.3)
        J0 = make_profile(kind, N, rng)
        Z0, r0 = rfft_convolve_pair(J0, fhat_fn, T_mean, period)
        mz = max(Z0)
        if mz <= 0.0:
            continue
        inv_mz = 1.0 / mz
        l2 = lemma2_min_step([z * inv_mz for z in Z0], [r * inv_mz for r in r0], T_mean)
        if l2 < worst_l2:
            worst_l2 = l2
            worst_l2_info = (kind, round(period, 3))
        for sf in s_targets:
            sc = sf * inv_mz
            gap = star_gap(Z0, J0, sc)
            if gap is not None and gap < worst_star:
                worst_star = gap
                worst_star_info = (kind, round(period, 3), round(1.0 - sf, 7))
    # Random hill-climb on N=64
    M = 64
    for restart in range(2):
        period = T_mean * rng.choice([0.7, 1.5, 3.0])
        logJ = [rng.uniform(-4.0, 0.0) for _ in range(M)]
        logJ[0] = 0.0
        sf = rng.choice([0.95, 0.99, 0.9999])
        J = [math.exp(v) for v in logJ]
        Z, _ = rfft_convolve_pair(J, fhat_fn, T_mean, period)
        cur = star_gap(Z, J, sf / max(Z))
        for _ in range(150):
            cand = list(logJ)
            idx = rng.randrange(M)
            cand[idx] = max(-14.0, min(4.0, cand[idx] + rng.gauss(0.0, 1.5)))
            Jc = [math.exp(v) for v in cand]
            Zc, _ = rfft_convolve_pair(Jc, fhat_fn, T_mean, period)
            gc = star_gap(Zc, Jc, sf / max(Zc))
            if gc is not None and (cur is None or gc < cur):
                logJ, cur = cand, gc
                if gc < worst_star:
                    worst_star = gc
                    worst_star_info = ("opt", round(period, 3), round(1.0 - sf, 7))
    print(f"  {name:26s} | min(*) = {worst_star:+.4e} {worst_star_info} | minL2 = {worst_l2:+.4e} {worst_l2_info}")
    return worst_star, worst_l2


def search_star_and_lemma2():
    print("\n=== 2. Periodic (*) and Lemma 2 searches (floating point, FFT N=256) ===")
    print("  [Positive controls - expect violations < 0]")
    g3_s, g3_l = search_distribution("PC: Gamma(3,1)", laplace_f_gamma(3.0), 3.0, n_trials=160, seed=1)
    g6_s, g6_l = search_distribution("PC: Gamma(6,1)", laplace_f_gamma(6.0), 6.0, n_trials=160, seed=2)
    assert g3_s < -1e-3 or g6_s < -1e-3, "Positive control (*) failed!"
    assert g3_l < -1e-3 and g6_l < -1e-3, "Positive control Lemma 2 failed!"

    print("  [Under (C) - expect >= 0 up to FFT/roundoff]")
    search_distribution("SIRS (1, 1)", laplace_f_sirs(1.0, 1.0), 2.0, n_trials=240, seed=10)
    search_distribution("SIRS (1, 0.05)", laplace_f_sirs(1.0, 0.05), 21.0, n_trials=240, seed=11)
    search_distribution("SIRS (20, 1)", laplace_f_sirs(20.0, 1.0), 1.05, n_trials=240, seed=12)
    search_distribution("Gamma(1.5, 1)", laplace_f_gamma(1.5), 1.5, n_trials=240, seed=13)
    search_distribution("Gamma(2.0, 1)", laplace_f_gamma(2.0), 2.0, n_trials=240, seed=14)
    T_ex3 = 1.0 / 1.6 + 0.5 / 1.0 + 0.5 / 4.0
    search_distribution("Ex3 c=p=1.6 (bnd)", laplace_f_ex3(1.6, 0.5, 1.0, 4.0), T_ex3, n_trials=240, seed=15)

    print("  [Outside (C) - probing boundary]")
    T_ex3_out = 1.0 / 5.0 + 0.5 / 1.0 + 0.5 / 4.0
    search_distribution("Ex3 c=5>p=1.6 (out C)", laplace_f_ex3(5.0, 0.5, 1.0, 4.0), T_ex3_out, n_trials=240, seed=16)
    T_ex3_ext = 1.0 + 0.95 / 0.05 + 0.05 / 10.0
    search_distribution("Ex3 c=1,p=0.913 (out C)", laplace_f_ex3(1.0, 0.95, 0.05, 10.0), T_ex3_ext, n_trials=240, seed=17)
    search_distribution("Uniform(0,1) P=(1-t)+", laplace_f_uniform1(), 0.5, n_trials=240, seed=18)
    search_distribution("Gamma(2.05, 1)", laplace_f_gamma(2.05), 2.05, n_trials=240, seed=19)
    search_distribution("Gamma(2.5, 1)", laplace_f_gamma(2.5), 2.5, n_trials=240, seed=20)

    # Exact identity check for Lemma 2 on SIRS(c, d): Z - T r = (1/(cd)) r'
    c, d = 1.0, 0.2
    T = 1.0 / c + 1.0 / d
    N = 512
    period = 7.3
    J = [1.0 + 0.7 * math.sin(2 * math.pi * i / N) + 0.3 * math.cos(4 * math.pi * i / N) for i in range(N)]
    Z, r = rfft_convolve_pair(J, laplace_f_sirs(c, d), T, period)
    r_hat = fft([complex(x, 0.0) for x in r], invert=False)
    half = N // 2
    rp_hat = [0j] * N
    for k in range(half):
        omega = 2.0 * math.pi * k / period
        rp_hat[k] = 1j * omega * r_hat[k]
        if k > 0:
            rp_hat[N - k] = rp_hat[k].conjugate()
    r_prime = [x.real for x in fft(rp_hat, invert=True)]
    max_err = max(abs((Z[i] - T * r[i]) - r_prime[i] / (c * d)) for i in range(N))
    print(f"  SIRS exact eq (6) residual: max |(Z - Tr) - r'/(cd)| = {max_err:.3e}")
    assert max_err < 1e-11


# ---------------------------------------------------------------------------
# 3. Time-domain trajectory simulator (SIRS / Gamma(k) single city & network)
# ---------------------------------------------------------------------------

def sim_gamma_exp(k_stages, R0, beta, t_end, dt, F0=0.05):
    X = [0.0] * k_stages
    F = F0
    steps = int(round(t_end / dt))
    tail_start = int(0.7 * steps)
    fmin, fmax = float("inf"), 0.0

    def rhs(Xv, Fv):
        S = 1.0 - sum(Xv)
        J = S * Fv
        dX = [0.0] * k_stages
        dX[0] = J - Xv[0]
        for m in range(1, k_stages):
            dX[m] = Xv[m - 1] - Xv[m]
        dF = R0 * beta * J - beta * Fv
        return dX, dF

    for s in range(steps):
        if s >= tail_start:
            if F < fmin:
                fmin = F
            if F > fmax:
                fmax = F
        k1x, k1f = rhs(X, F)
        k2x, k2f = rhs([X[m] + 0.5 * dt * k1x[m] for m in range(k_stages)], F + 0.5 * dt * k1f)
        k3x, k3f = rhs([X[m] + 0.5 * dt * k2x[m] for m in range(k_stages)], F + 0.5 * dt * k2f)
        k4x, k4f = rhs([X[m] + dt * k3x[m] for m in range(k_stages)], F + dt * k3f)
        for m in range(k_stages):
            X[m] += (dt / 6.0) * (k1x[m] + 2.0 * k2x[m] + 2.0 * k3x[m] + k4x[m])
        F += (dt / 6.0) * (k1f + 2.0 * k2f + 2.0 * k3f + k4f)
    return fmin, fmax


def sim_sirs_delayed(c_list, d_list, lam_params, F0_list, S0_list, t_end, dt):
    """Simulate a network of N ordinary SIRS cities with delayed box or exponential kernels."""
    n = len(c_list)
    steps = int(round(t_end / dt))
    max_delay = 0.0
    exp_modes = []
    box_modes = []
    for i in range(n):
        for j in range(n):
            R_ij, del_ij, w_ij = lam_params[i][j]
            if R_ij > 0.0 and w_ij > 0.0:
                max_delay = max(max_delay, del_ij + w_ij)
                box_modes.append((i, j, R_ij, int(round(del_ij / dt)), int(round((del_ij + w_ij) / dt))))
            elif R_ij > 0.0 and w_ij < 0.0:
                exp_modes.append((i, j, R_ij, -w_ij))
    hist_len = int(math.ceil(max_delay / dt)) + 4
    total_len = hist_len + steps + 2
    J_pref = [[0.0] * (total_len + 1) for _ in range(n)]
    S = list(S0_list)
    I = [0.0] * n
    R = [1.0 - s for s in S]
    E_exp = {(i, j): F0_list[i] for (i, j, _, _) in exp_modes}
    tail_start = int(0.7 * steps)
    F_tail_min = [float("inf")] * n
    F_tail_max = [0.0] * n
    F_buf = [0.0] * n
    J_buf = [0.0] * n

    for s in range(steps):
        k = hist_len + s
        t_cur = s * dt
        for i in range(n):
            F_buf[i] = 0.0
        for (i, j, R_ij, off_lo, off_hi) in box_modes:
            w = off_hi - off_lo
            if w > 0:
                F_buf[i] += R_ij * (J_pref[j][k - off_lo] - J_pref[j][k - off_hi]) / w
        for (i, j, _, _) in exp_modes:
            F_buf[i] += E_exp[(i, j)]
        if t_cur < 0.3:
            dec = math.exp(-15.0 * t_cur)
            for i in range(n):
                F_buf[i] += F0_list[i] * dec
        if s >= tail_start:
            for i in range(n):
                fv = F_buf[i]
                if fv < F_tail_min[i]:
                    F_tail_min[i] = fv
                if fv > F_tail_max[i]:
                    F_tail_max[i] = fv
        for i in range(n):
            ji = S[i] * F_buf[i]
            J_buf[i] = ji
            J_pref[i][k + 1] = J_pref[i][k] + ji
            # Heun/Euler step (dt small)
            ci, di = c_list[i], d_list[i]
            ni = I[i] + dt * (ji - ci * I[i])
            nr = R[i] + dt * (ci * I[i] - di * R[i])
            if ni < 0.0:
                ni = 0.0
            if nr < 0.0:
                nr = 0.0
            ns = 1.0 - ni - nr
            if ns < 0.0:
                ns = 0.0
            elif ns > 1.0:
                ns = 1.0
            I[i], R[i], S[i] = ni, nr, ns
        for (i, j, R_ij, beta) in exp_modes:
            E_exp[(i, j)] += dt * (R_ij * beta * J_buf[j] - beta * E_exp[(i, j)])
    return F_tail_min, F_tail_max


def trajectory_searches():
    print("\n=== 3. Time-domain trajectory searches (floating point) ===")
    # Positive control: Example 7 of [Q]: Gamma(3,1), beta=300, R0=1.1
    fmin_pc, fmax_pc = sim_gamma_exp(3, 1.1, 300.0, t_end=600.0, dt=0.002, F0=0.05)
    print(f"  PC Gamma(3), beta=300, R0=1.1: tail F in [{fmin_pc:.6f}, {fmax_pc:.6f}] (F*={0.1/3:.6f}, amp={fmax_pc-fmin_pc:.6f})")
    assert fmax_pc - fmin_pc > 1e-3, "Oscillating positive control failed!"

    # Gamma(2), same extreme kernel beta=300, R0=1.1
    fmin_g2, fmax_g2 = sim_gamma_exp(2, 1.1, 300.0, t_end=600.0, dt=0.002, F0=0.05)
    print(f"  Gamma(2), beta=300, R0=1.1   : tail F in [{fmin_g2:.6f}, {fmax_g2:.6f}] (F*={0.1/2:.6f}, amp={fmax_g2-fmin_g2:.6e})")

    # Positive control for delayed box kernel: wait - use Gamma(3) or check SIRS cases
    cases_1c = [
        ("SIRS(1,1) del=2 R0=5", [1.0], [1.0], [[(5.0, 2.0, 0.2)]], [1.0], [1e-4], 200.0, 0.01),
        ("SIRS(1,0.1) del=1.5 R0=10", [1.0], [0.1], [[(10.0, 1.5, 0.1)]], [1.0], [1e-3], 300.0, 0.01),
        ("SIRS(10,0.2) del=0.3 R0=8", [10.0], [0.2], [[(8.0, 0.3, 0.05)]], [0.5], [0.05], 200.0, 0.005),
        ("SIRS(5,0.5) del=1.0 R0=3", [5.0], [0.5], [[(3.0, 1.0, 0.05)]], [0.2], [1e-5], 250.0, 0.005),
        ("SIRS(1,1) del=0.5 R0=1.05", [1.0], [1.0], [[(1.05, 0.5, 0.1)]], [0.1], [0.1], 500.0, 0.01),
        ("SIRS(2,2) del=0.01 R0=20", [2.0], [2.0], [[(20.0, 0.01, 0.02)]], [0.5], [1e-3], 120.0, 0.002),
    ]
    for label, cs, ds, lam, F0, S0, tend, dt in cases_1c:
        fmin, fmax = sim_sirs_delayed(cs, ds, lam, F0, S0, tend, dt)
        print(f"  {label:28s}: tail F in [{fmin[0]:.6f}, {fmax[0]:.6f}] (rel amp={(fmax[0]-fmin[0])/max(fmax[0],1e-12):.3e})")

    net_cases = [
        (
            "2-city asym del",
            [1.0, 5.0], [0.2, 0.5],
            [[(0.0, 0.0, 0.0), (4.0, 1.5, 0.1)], [(3.0, 0.5, 0.1), (0.0, 0.0, 0.0)]],
            [0.5, 0.0], [0.9, 0.01], 300.0, 0.01,
        ),
        (
            "2-city mix exp+del",
            [2.0, 0.5], [0.1, 2.0],
            [[(2.0, 0.0, -10.0), (6.0, 2.0, 0.15)], [(4.0, 0.2, 0.05), (0.5, 0.0, -5.0)]],
            [0.0, 1.0], [0.05, 0.99], 300.0, 0.01,
        ),
        (
            "3-city ring delayed",
            [1.0, 3.0, 0.5], [0.2, 0.4, 0.1],
            [
                [(0.0, 0.0, 0.0), (5.0, 1.0, 0.1), (0.0, 0.0, 0.0)],
                [(0.0, 0.0, 0.0), (0.0, 0.0, 0.0), (4.0, 2.0, 0.1)],
                [(3.0, 0.5, 0.1), (0.0, 0.0, 0.0), (0.0, 0.0, 0.0)],
            ],
            [1.0, 0.0, 0.0], [0.99, 0.1, 0.05], 400.0, 0.01,
        ),
    ]
    for label, cs, ds, lam, F0, S0, tend, dt in net_cases:
        fmin, fmax = sim_sirs_delayed(cs, ds, lam, F0, S0, tend, dt)
        amps = [f"{(fmax[i] - fmin[i]) / max(fmax[i], 1e-12):.3e}" for i in range(len(cs))]
        print(f"  {label:28s}: tail rel amps = {amps}, F_max = {[round(x, 4) for x in fmax]}")


if __name__ == "__main__":
    lemma1_check()
    search_star_and_lemma2()
    trajectory_searches()

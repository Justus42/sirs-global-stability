"""High-precision verification of candidates from check_block_b.py:
1. Check whether the apparent SIRS(1,1) / Gamma(1.5) / Uniform(0,1) violations of (*)
   were FFT Gibbs artifacts by using exact analytical/piecewise-constant periodic
   convolution for SIRS(c,d) and exact quadrature for Uniform(0,1) and Gamma(2).
2. Run long-horizon simulations of SIRS(1,0.1) del=1.5 R0=10, SIRS(5,0.5) del=1.0 R0=3,
   and 3-city ring delayed to distinguish slow damping from persistent oscillations!
3. Also check admissibility of lambda(t) = box on [del, del+w] for SIRS(c, d)!
   (Wait: for SIRS, P(t) > 0 for all t > 0, so ANY bounded compactly supported lambda IS admissible!)
4. Check the linearized characteristic equation of SIRS(c,d) with box kernel at (1,0.1,1.5,10)
   and (5,0.5,1.0,3).
"""

import cmath
import math
import random


# ---------------------------------------------------------------------------
# 1. Exact piecewise-constant periodic convolution for SIRS(c, d)
# ---------------------------------------------------------------------------

def exact_periodic_sirs_matrix(c, d, period, M):
    """For piecewise-constant J_k on [k*h, (k+1)*h), h = period/M,
    compute exact linear maps J -> Z and J -> r at grid points t_i = i*h
    (and midpoint/subgrid values for accurate integral of ln S).
    Note: I' = J - c*I, R' = c*I - d*R, Z = I + R, r = d*R.
    """
    h = period / M
    # Exact propagation of [I, R] over interval dt with constant J=j:
    # I(t+dt) = e^{-c dt} I + (1 - e^{-c dt})/c * j
    # If c != d:
    #   R(t+dt) = e^{-d dt} R + c/(c-d) * (e^{-d dt} - e^{-c dt}) * I
    #           + [1/d - (c e^{-d dt} - d e^{-c dt}) / (d(c-d))] * j
    # If c == d:
    #   R(t+dt) = e^{-c dt} R + c dt e^{-c dt} I + [1/c - (1 + c dt) e^{-c dt}/c] * j
    def step(I, R, j, dt):
        ec = math.exp(-c * dt)
        nI = ec * I + (1.0 - ec) / c * j
        if abs(c - d) > 1e-12 * max(c, d):
            ed = math.exp(-d * dt)
            nR = ed * R + (c / (c - d)) * (ed - ec) * I + (
                1.0 / d - (c * ed - d * ec) / (d * (c - d))
            ) * j
        else:
            nR = ec * R + c * dt * ec * I + (1.0 / c - (1.0 + c * dt) * ec / c) * j
        return nI, nR

    # Find periodic steady state by iterating 40 periods (or exact linear solve)
    # Use a 2D affine map over one period: x_{end} = A * x_0 + b
    def run_period(I0, R0, J):
        I, R = I0, R0
        for k in range(M):
            I, R = step(I, R, J[k], h)
        return I, R

    def exact_eval(J, sub=4):
        # Compute A (2x2) and b (2)
        bI, bR = run_period(0.0, 0.0, J)
        zI1, zR1 = run_period(1.0, 0.0, J)
        zI2, zR2 = run_period(0.0, 1.0, J)
        a11, a21 = zI1 - bI, zR1 - bR
        a12, a22 = zI2 - bI, zR2 - bR
        # Solve (I - A) x = b
        m11, m12 = 1.0 - a11, -a12
        m21, m22 = -a21, 1.0 - a22
        det = m11 * m22 - m12 * m21
        I = (m22 * bI - m12 * bR) / det
        R = (-m21 * bI + m11 * bR) / det
        # Integrate on sub-intervals using exact step
        dt = h / sub
        Z_sub = []
        r_sub = []
        J_sub = []
        for k in range(M):
            jk = J[k]
            for _ in range(sub):
                Z_sub.append(I + R)
                r_sub.append(d * R)
                J_sub.append(jk)
                I, R = step(I, R, jk, dt)
        # Trapezoidal/midpoint accuracy on Z_sub (left endpoint) - use sub=8 for accuracy
        return Z_sub, r_sub, J_sub

    return exact_eval


def check_exact_sirs():
    print("=== 1. Exact continuous-time SIRS(c, d) check of (*) and Lemma 2 ===")
    rng = random.Random(12345)
    for (c, d) in [(1.0, 1.0), (1.0, 0.05), (20.0, 1.0), (5.0, 0.5)]:
        T = 1.0 / c + 1.0 / d
        worst_star = float("inf")
        worst_l2 = float("inf")
        for trial in range(40):
            period = T * rng.choice([0.3, 0.7, 1.4, 3.0, 8.0])
            M = 32
            ev = exact_periodic_sirs_matrix(c, d, period, M)
            if trial % 2 == 0:
                logJ = [rng.uniform(-8.0, 0.0) for _ in range(M)]
            else:
                # extreme single/double spike
                logJ = [-12.0] * M
                logJ[0] = 0.0
                if trial % 4 == 1:
                    logJ[M // 2] = rng.uniform(-3.0, 0.0)
            J = [math.exp(v) for v in logJ]
            Z, r, Js = ev(J, sub=8)
            mz = max(Z)
            # Check Lemma 2 on step functions
            n = len(Z)
            pairs = sorted(zip(r, Z), key=lambda p: p[0])
            suf = 0.0
            for i in range(n - 1, -1, -1):
                suf += pairs[i][1] - T * pairs[i][0]
                if i == 0 or pairs[i][0] > pairs[i - 1][0] + 1e-13:
                    worst_l2 = min(worst_l2, suf / (n * mz))
            # Check (*) at several scales including very close to S = 0
            for eps in [0.1, 0.01, 1e-3, 1e-4, 1e-5]:
                sc = (1.0 - eps) / mz
                sumJ = sumJS = sumlnS = 0.0
                for k in range(n):
                    S = 1.0 - sc * Z[k]
                    jk = sc * Js[k]
                    sumJ += jk
                    sumJS += jk / S
                    sumlnS += math.log(S)
                gap = ((sumJS / n) * math.exp(sumlnS / n) - (sumJ / n)) / (sumJ / n)
                worst_star = min(worst_star, gap)
        print(f"  SIRS({c:4.1f},{d:4.2f}) exact (sub=8): min (*) = {worst_star:+.6e}, min L2 = {worst_l2:+.6e}")


# ---------------------------------------------------------------------------
# 2. Exact piecewise-constant periodic convolution for Uniform(0,1) P=(1-t)+
# ---------------------------------------------------------------------------

def exact_uniform_star_search():
    print("\n=== 2. Exact Uniform(0,1) P(t)=(1-t)+ check of (*) ===")
    rng = random.Random(999)
    worst = float("inf")
    worst_info = None
    # On period tau, for Dirac pulse train J(t) = sum_k a_k delta(t - t_k),
    # for Uniform(0,1), S(t) is piecewise linear!
    # Also test piecewise-constant J on M bins with exact integral!
    for trial in range(400):
        tau = 10.0 ** rng.uniform(-0.8, 0.7)
        M = 64
        h = tau / M
        # Random spike / log-uniform J
        mode = trial % 3
        if mode == 0:
            J = [0.0] * M
            J[0] = 1.0
            if rng.random() < 0.7:
                J[rng.randrange(1, M)] = 10.0 ** rng.uniform(-3.0, 0.5)
        elif mode == 1:
            J = [math.exp(rng.uniform(-6.0, 0.0)) for _ in range(M)]
        else:
            w = rng.randint(1, M // 2)
            J = [1.0 if i < w else 0.0 for i in range(M)]
        # Exact Z at grid points t_i = i*h for piecewise-constant J:
        # Z(t_i) = sum_{m=0}^{inf} J_{(i - 1 - m) mod M} * int_{m*h}^{(m+1)*h} P(u) du
        weights = []
        m = 0
        while m * h < 1.0:
            a = m * h
            b = min((m + 1) * h, 1.0)
            # int_a^b (1 - u) du = (b - a) - 0.5*(b^2 - a^2)
            weights.append((b - a) - 0.5 * (b * b - a * a))
            m += 1
        Z = [0.0] * M
        for i in range(M):
            s = 0.0
            for m, w in enumerate(weights):
                s += w * J[(i - 1 - m) % M]
            Z[i] = s
        mz = max(Z)
        for eps in [0.1, 0.01, 1e-3, 1e-4]:
            sc = (1.0 - eps) / mz
            # Note: at bin k, J is constant = sc*J[k], S goes linearly from S[k] to S[k+1]
            # Use exact integral of 1/S and ln S on each bin!
            sumJ = sumJS = sumlnS = 0.0
            for k in range(M):
                s0 = 1.0 - sc * Z[k]
                s1 = 1.0 - sc * Z[(k + 1) % M]
                jk = sc * J[k]
                sumJ += jk
                if abs(s1 - s0) > 1e-12:
                    avg_inv = (math.log(s1) - math.log(s0)) / (s1 - s0)
                    avg_ln = (s1 * math.log(s1) - s0 * math.log(s0)) / (s1 - s0) - 1.0
                else:
                    avg_inv = 1.0 / (0.5 * (s0 + s1))
                    avg_ln = math.log(0.5 * (s0 + s1))
                sumJS += jk * avg_inv
                sumlnS += avg_ln
            gap = ((sumJS / M) * math.exp(sumlnS / M) - (sumJ / M)) / (sumJ / M)
            if gap < worst:
                worst = gap
                worst_info = (mode, round(tau, 4), eps)
    print(f"  Uniform(0,1) exact piecewise-linear S: min (*) = {worst:+.6e} {worst_info}")


# ---------------------------------------------------------------------------
# 3. Long-horizon check of the delayed SIRS trajectories
# ---------------------------------------------------------------------------

def long_horizon_sirs():
    print("\n=== 3. Long-horizon check of delayed SIRS trajectories ===")
    import sys
    sys.path.append("pruefungen/code/antigravity-sirs-satz")
    from check_block_b import sim_sirs_delayed

    cases = [
        ("SIRS(1,0.1) del=1.5 R0=10", [1.0], [0.1], [[(10.0, 1.5, 0.1)]], [1.0], [1e-3], [300.0, 800.0, 1600.0], 0.01),
        ("SIRS(5,0.5) del=1.0 R0=3", [5.0], [0.5], [[(3.0, 1.0, 0.05)]], [0.2], [1e-5], [250.0, 600.0, 1200.0], 0.005),
        ("2-city asym del", [1.0, 5.0], [0.2, 0.5],
         [[(0.0, 0.0, 0.0), (4.0, 1.5, 0.1)], [(3.0, 0.5, 0.1), (0.0, 0.0, 0.0)]],
         [0.5, 0.0], [0.9, 0.01], [300.0, 800.0, 1600.0], 0.01),
        ("3-city ring delayed", [1.0, 3.0, 0.5], [0.2, 0.4, 0.1],
         [[(0.0, 0.0, 0.0), (5.0, 1.0, 0.1), (0.0, 0.0, 0.0)],
          [(0.0, 0.0, 0.0), (0.0, 0.0, 0.0), (4.0, 2.0, 0.1)],
          [(3.0, 0.5, 0.1), (0.0, 0.0, 0.0), (0.0, 0.0, 0.0)]],
         [1.0, 0.0, 0.0], [0.99, 0.1, 0.05], [400.0, 1000.0, 2000.0], 0.01),
    ]
    for label, cs, ds, lam, F0, S0, tends, dt in cases:
        print(f"  {label}:")
        for tend in tends:
            fmin, fmax = sim_sirs_delayed(cs, ds, lam, F0, S0, tend, dt)
            amps = [f"{(fmax[i] - fmin[i]) / max(fmax[i], 1e-12):.3e}" for i in range(len(cs))]
            print(f"    t_end={tend:6.0f}: rel amps = {amps}, F_max = {[round(x, 5) for x in fmax]}")


if __name__ == "__main__":
    check_exact_sirs()
    exact_uniform_star_search()
    long_horizon_sirs()

"""Independent numerical checks for Block A (short infection, long immunity).

Checks:
1. Exact Decimal / rational bounds for (sqrt(gamma0) - sqrt(delta0))^2,
   1.5 * gamma0 threshold, old threshold 39, and homogeneous R0 values.
2. Verification of the ShortExampleTheorem witness (R0, force(pop), monotonicity).
3. High-precision ODE check of the cohort comparison lemma (Section 1 of BEWEIS.md)
   on random piecewise-constant rate profiles at and slightly above the bound,
   plus a counterexample check when delta0 > gamma0 (to sanity-check the script).
4. Check of the missing (1 - exp(-gamma0 * sigma)) factor in the prose
   interpretation of force(pop) <= 1.5 * gamma0 when infectiousness is near age 0.
"""

from decimal import Decimal, getcontext
import math
import random

getcontext().prec = 60


def exact_bounds():
    print("=== 1. Exact/high-precision numeric checks ===")
    g0 = Decimal(365) / Decimal(14)
    d0 = Decimal(2)
    F = (g0.sqrt() - d0.sqrt()) ** 2
    print(f"gamma0 = 365/14 = {g0:.10f}")
    print(f"delta0 = 2")
    print(f"F = (sqrt(gamma0) - sqrt(2))^2 = {F:.12f}")
    print(f"F >= 13: {F >= 13}")
    print(f"gamma0 / 2 = {g0 / 2:.12f}")
    print(f"F >= gamma0 / 2: {F >= g0 / 2}")
    print(f"1 + F / gamma0 = {1 + F / g0:.12f}")

    # Exact threshold gamma* where (sqrt(gamma) - sqrt(2))^2 = gamma / 2
    g_star = Decimal(4) * (Decimal(3) + Decimal(2) * Decimal(2).sqrt())
    print(f"min gamma0 for F >= gamma0/2: {g_star:.10f} (days: {Decimal(365) / g_star:.6f})")
    print(f"old bound 39 -> 365/39 days = {Decimal(365) / Decimal(39):.6f}")

    # Homogeneous SIRS R0 where lambda* hits 13 and F
    r0_13 = Decimal(1) + Decimal(13) * (g0 + d0) / (g0 * d0)
    r0_F = Decimal(1) + F * (g0 + d0) / (g0 * d0)
    print(f"homogeneous R0 for lambda* = 13: {r0_13:.8f}")
    print(f"homogeneous R0 for lambda* = F : {r0_F:.8f}")

    # Check best_factor identity at (g0, d0)
    c = (g0.sqrt() - d0.sqrt()) / d0.sqrt()
    lhs = (Decimal(1) + c) * d0 + (Decimal(1) + Decimal(1) / c) * F
    print(f"best_factor c = {c:.10f}, lhs - gamma0 = {lhs - g0:.2e}")


def short_example_check():
    print("\n=== 2. ShortExampleTheorem witness check ===")
    # a1=1, a2=2, a3=3, omega=4, b=1 on (0,2), 0.9 on [2,4), g=365/14, d=2, h=3g/B on [3,4]
    g = 365.0 / 14.0
    # Survival on [3,4] is (4 - sigma), integral is 1/2
    H0_over_g = 3.0 * 0.5
    print(f"H0 / gamma0 = {H0_over_g:.12f} (<= 1.5)")

    # Exact A(sigma) solution to A' = b(sigma) - g*A, A(0)=0
    A2 = (1.0 - math.exp(-2.0 * g)) / g
    # On [3,4]: A(s) = 0.9/g + (A2 - 0.9/g)*exp(-g*(s-2))
    # Integral_3^4 (4 - s) * exp(-g*(s-2)) ds computed analytically:
    # Let u = s - 3 in [0,1]: int_0^1 (1-u) exp(-g*(u+1)) du = exp(-g) * [ (g - 1 + exp(-g)) / g^2 ]
    int_decay = math.exp(-g) * (g - 1.0 + math.exp(-g)) / (g * g)
    R0 = 3.0 * g * (0.5 * (0.9 / g) + (A2 - 0.9 / g) * int_decay)
    A3 = 0.9 / g + (A2 - 0.9 / g) * math.exp(-g)
    print(f"A(3)*g = {A3 * g:.12f} (Lean bound: >= 0.8)")
    print(f"exact R0 = {R0:.12f} (> 1)")

    # Note: maximum equilibrium force of infection in this witness is <= 0.5*g ~ 13.036
    print(f"low_of_weak upper bound on lambda = 0.5 * gamma0 = {0.5 * g:.6f} (> 13!)")


def cohort_step(s, i, l, g, w, dt):
    """Exact propagation of linear 2D cohort ODE on interval dt with constant (l, g, w)."""
    # s' = -(l+w) s - w i + w
    # i' =  l s     - g i
    # Equilibrium:
    det = (l + w) * g + l * w  # = l*g + w*g + l*w
    s_eq = (w * g) / det
    i_eq = (l * w) / det
    if det == 0.0:
        # l=w=0 => s const, i decays
        return s, i * math.exp(-g * dt)
    u0 = s - s_eq
    v0 = i - i_eq
    # Matrix A = [[-(l+w), -w], [l, -g]]
    tr = -(l + w + g)
    # disc = (l+w-g)^2 - 4 l w
    disc = (l + w - g) ** 2 - 4.0 * l * w
    half = 0.5 * tr
    if disc > 0.0:
        mu = 0.5 * math.sqrt(disc)
        lam1, lam2 = half + mu, half - mu
        e1, e2 = math.exp(lam1 * dt), math.exp(lam2 * dt)
        # exp(A dt) = ((lam1 e2 - lam2 e1) I + (e1 - e2) A) / (lam1 - lam2)
        denom = lam1 - lam2
        c0 = (lam1 * e2 - lam2 * e1) / denom
        c1 = (e1 - e2) / denom
        u = c0 * u0 + c1 * (-(l + w) * u0 - w * v0)
        v = c0 * v0 + c1 * (l * u0 - g * v0)
    elif disc < 0.0:
        om = 0.5 * math.sqrt(-disc)
        e = math.exp(half * dt)
        co, si = math.cos(om * dt), math.sin(om * dt)
        # exp(A dt) = e * (co * I + (si/om) * (A - half*I))
        u = e * (co * u0 + (si / om) * ((-(l + w) - half) * u0 - w * v0))
        v = e * (co * v0 + (si / om) * (l * u0 + (-g - half) * v0))
    else:
        e = math.exp(half * dt)
        u = e * (u0 + dt * ((-(l + w) - half) * u0 - w * v0))
        v = e * (v0 + dt * (l * u0 + (-g - half) * v0))
    return s_eq + u, i_eq + v


def simulate_ratio(g_list, w_list, l_list, dt_list, k):
    s1, i1 = 1.0, 0.0
    s2, i2 = 1.0, 0.0
    max_ratio = 0.0
    for g, w, l, dt in zip(g_list, w_list, l_list, dt_list):
        s1, i1 = cohort_step(s1, i1, l, g, w, dt)
        s2, i2 = cohort_step(s2, i2, k * l, g, w, dt)
        if i1 > 0:
            max_ratio = max(max_ratio, i2 / (k * i1))
    return max_ratio


def cohort_lemma_checks():
    print("\n=== 3. Cohort lemma checks (floating point) ===")
    rng = random.Random(20261227)

    # Positive control 1: violates l2 <= F (gamma=5, delta=1, pulse l2=200)
    g_pc = [5.0, 5.0, 5.0]
    w_pc = [1.0, 1.0, 1.0]
    l_pc = [0.5, 100.0, 0.001]
    dt_pc = [3.0, 0.05, 3.0]
    ratio_pc = simulate_ratio(g_pc, w_pc, l_pc, dt_pc, 2.0)
    print(f"Positive control 1 (gamma=5, delta=1, pulse l2=200): max i2/(2*i1) = {ratio_pc:.8f} (expect > 1)")
    assert ratio_pc > 1.0, "Positive control 1 failed!"

    # Positive control 2: same (gamma0, delta0) = (365/14, 2) but pulse above F0
    g0 = 365.0 / 14.0
    w0 = 2.0
    ratio_pc2 = simulate_ratio([g0, g0, g0], [w0, w0, w0], [2.0, 200.0, 1e-6], [1.0, 0.05, 1.5], 2.0)
    print(f"Positive control 2 (g0=365/14, d0=2, pulse l2=400): max i2/(2*i1) = {ratio_pc2:.8f} (expect > 1)")
    assert ratio_pc2 > 1.0, "Positive control 2 failed!"

    # Test bound violated just barely with delta0 > gamma0:
    # Take g=gamma0=1, w=delta0=2, F=(sqrt(1)-sqrt(2))^2 = 3 - 2sqrt(2) ~ 0.17157.
    # For constant l1, l2 <= F, check if ratio can exceed 1 with pulsed l.
    F_inv = (math.sqrt(1.0) - math.sqrt(2.0)) ** 2
    max_inv = 0.0
    for _ in range(500):
        k = rng.uniform(1.05, 5.0)
        n = rng.randint(3, 8)
        dt_list = [rng.uniform(0.05, 2.0) for _ in range(n)]
        l_list = [rng.choice([1e-4, F_inv / k]) for _ in range(n)]
        r = simulate_ratio([1.0] * n, [2.0] * n, l_list, dt_list, k)
        max_inv = max(max_inv, r)
    print(f"Test with delta0=2 > gamma0=1, l2 <= F={F_inv:.5f}: max i2/(k*i1) = {max_inv:.8f}")

    # Test 2000 random profiles AT the valid boundary g=365/14, w=2, F=(sqrt(g)-sqrt(2))^2
    g0 = 365.0 / 14.0
    w0 = 2.0
    F0 = (math.sqrt(g0) - math.sqrt(w0)) ** 2
    worst = 0.0
    worst_detail = None
    for trial in range(2000):
        k = rng.uniform(1.001, 10.0)
        n = rng.randint(2, 10)
        dt_list = [rng.uniform(0.01, 2.0) for _ in range(n)]
        g_list = [g0 if rng.random() < 0.7 else rng.uniform(g0, 2.0 * g0) for _ in range(n)]
        w_list = [w0 if rng.random() < 0.7 else rng.uniform(0.0, w0) for _ in range(n)]
        l_list = [F0 / k if rng.random() < 0.5 else rng.uniform(1e-5, F0 / k) for _ in range(n)]
        r = simulate_ratio(g_list, w_list, l_list, dt_list, k)
        if r > worst:
            worst = r
            worst_detail = (k, n)
    print(f"2000 random profiles at valid boundary (g0=365/14, d0=2, l2<=F0): max i2/(k*i1) = {worst:.12f} {worst_detail}")


def prose_factor_check():
    print("\n=== 4. Missing (1 - exp(-gamma0 * sigma)) factor in prose explanation of 1.5*gamma0 ===")
    # If infectiousness is concentrated on [0, eps] with eps << 1/gamma0,
    # R0_hyp = (b_max / gamma0) * int h(sigma) pop(sigma) (1 - exp(-gamma0 * sigma)) dsigma
    # whereas force(pop)/gamma0 = (b_max / gamma0) * int h(sigma) pop(sigma) dsigma.
    g0 = 365.0 / 14.0
    for eps in [0.005, 0.01, 0.02, 0.05, 0.5, 1.0]:
        # Uniform h on [0, eps] (ignoring tiny tail at omega for illustration)
        avg_factor = 1.0 - (1.0 - math.exp(-g0 * eps)) / (g0 * eps)
        print(f"h uniform on [0, {eps:.3f}] yr: R0_hyp / (force(pop)/gamma0) = {avg_factor:.6f}")


if __name__ == "__main__":
    exact_bounds()
    short_example_check()
    cohort_lemma_checks()
    prose_factor_check()

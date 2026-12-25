#!/usr/bin/env python3
"""
Independent verification script for the Lemma 1 coordinate transformation
(Netzsatz mit Todesfaellen, Lean ChallengeNetworkSAIRS model).

Tests:
  (a) Rate admissibility and exact ODE transformation (including p in [0, 1]
      and city-size scaling c_i = Lambda~_i / mu~_i).
  (b) Condition (M) from mR <= mA and mR <= mI, plus boundary cases:
      equality, deltaA=0, deltaI=0, gamma=0, nu=0, mR=0, f1=l1, closed cities.
  (d) Preservation in mixed networks (only some cities transformed):
      S0, R0_state, nextGen similarity D^-1 nextGen D, exact charpoly equality,
      exact RHS equality, Valid/irreducibility/Infectious preservation,
      and equivalence of (I1) and (I2+).

Uses ONLY Python standard library (fractions.Fraction for exact arithmetic
and decimal.Decimal with 100 digits precision for irrational f1).
Does NOT import or use any existing program from the repository.
"""

from __future__ import annotations

import decimal
import math
import random
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from typing import Any, List, Tuple

# Note on naming: Lean notation throughout this script!
#   kappa -> deltaA, gamma -> deltaI, delta -> gamma, eta -> mR, d_a -> mA, d_y -> mI.
#   alpha, nu, mu, p unchanged.
#   States: S, A, I, R. Matrices: betaA, betaI.


def is_irreducible(mat: List[List[Any]]) -> bool:
    """BFS check: every node can reach every other node via strictly positive edges.
    (Note: Lean's Matrix.IsIrreducible also requires n > 0 or strong connectedness;
     for n=1, positive entry (0,0) is checked.)"""
    n = len(mat)
    if n == 0:
        return True
    if n == 1:
        return mat[0][0] > 0
    for start in range(n):
        visited = set()
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(n):
                if mat[u][v] > 0 and v not in visited:
                    visited.add(v)
                    stack.append(v)
        if len(visited) != n:
            return False
    return True


def det_exact(mat: List[List[Any]], zero: Any, one: Any) -> Any:
    """Gaussian elimination determinant over an exact field (Fraction) or high-prec Decimal."""
    n = len(mat)
    a = [row[:] for row in mat]
    sign = one
    for i in range(n):
        pivot = None
        for r in range(i, n):
            if a[r][i] != zero:
                pivot = r
                break
        if pivot is None:
            return zero
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        piv = a[i][i]
        for r in range(i + 1, n):
            if a[r][i] != zero:
                factor = a[r][i] / piv
                for c in range(i, n):
                    a[r][c] -= factor * a[i][c]
    prod = sign
    for i in range(n):
        prod *= a[i][i]
    return prod


def eval_charpoly(mat: List[List[Any]], lam: Any, zero: Any, one: Any) -> Any:
    n = len(mat)
    m = [[(lam if i == j else zero) - mat[i][j] for j in range(n)] for i in range(n)]
    return det_exact(m, zero, one)


def poly_N(q: Any, alpha: Any, deltaA: Any, deltaI: Any, gamma: Any,
           mA: Any, mI: Any, mR: Any) -> Any:
    """Evaluate N(-q) = (e_hat - q)(r_hat - q)(rho_hat - q) - gamma*(deltaA*(rho_hat - q) + alpha*deltaI)."""
    r_hat = alpha + deltaA + mA
    rho_hat = gamma_i = deltaI + mI
    e_hat = gamma + mR
    return (e_hat - q) * (r_hat - q) * (gamma_i - q) - gamma * (deltaA * (rho_hat - q) + alpha * deltaI)


def poly_D(q: Any, gamma: Any, mR: Any, nu: Any) -> Any:
    """Evaluate D(-q) = q^2 - (gamma + mR + nu)*q + mR*nu."""
    return q * q - (gamma + mR + nu) * q + mR * nu


def f1_decimal(gamma: Decimal, mR: Decimal, nu: Decimal) -> Decimal:
    """Cancellation-free smaller root f1 >= 0 of q^2 - (gamma + mR + nu)*q + mR*nu = 0."""
    if mR == 0 or nu == 0:
        return Decimal(0)
    b = gamma + mR + nu
    disc = b * b - Decimal(4) * mR * nu
    assert disc >= 0, f"Negative discriminant: {disc}"
    return (Decimal(2) * mR * nu) / (b + disc.sqrt())


def transform_city(c: dict, f1: Any, zero: Any, one: Any) -> Tuple[dict, dict]:
    """
    Transform a single open city with nu > 0, mR > 0, gamma > 0, alpha > 0
    using Lemma 1 + vaccinated newborns + Lean population-size scaling c_i = Lambda~_i / mu~_i.

    Returns (new_city_rates, scaling_info).
    scaling_info has keys: c, kI, kR, alpha_ratio (= alpha / alpha~), Lambda_tilde, f1.
    """
    alpha = c["alpha"]
    deltaA = c["deltaA"]
    deltaI = c["deltaI"]
    gamma = c["gamma"]
    nu = c["nu"]
    mu = c["mu"]
    p = c["p"]
    mA = c["mA"]
    mI = c["mI"]
    mR = c["mR"]

    r_hat = alpha + deltaA + mA
    rho_hat = deltaI + mI

    mu_t = mu + f1
    nu_t = nu - f1
    gamma_t = gamma + mR - f1
    mR_t = zero
    deltaA_t = deltaA * gamma / gamma_t
    mA_t = zero
    alpha_t = r_hat - f1 - deltaA_t

    if deltaI > zero:
        deltaI_t = gamma * alpha * deltaI / (gamma_t * alpha_t)
    else:
        deltaI_t = zero
    mI_t = rho_hat - f1 - deltaI_t

    # Birth terms into S~ and R~ before rescaling city size
    Lambda_S = mu * (one - p)
    Lambda_R = mu * p * (gamma / gamma_t)
    Lambda_t = Lambda_S + Lambda_R
    p_t = Lambda_R / Lambda_t
    # Size scaling factor so new birth rate equals new natural death rate mu_t
    c_scale = Lambda_t / mu_t

    new_c = {
        "alpha": alpha_t,
        "deltaA": deltaA_t,
        "deltaI": deltaI_t,
        "gamma": gamma_t,
        "nu": nu_t,
        "mu": mu_t,
        "p": p_t,
        "mA": mA_t,
        "mI": mI_t,
        "mR": mR_t,
    }
    info = {
        "c": c_scale,
        "kI": alpha_t / (c_scale * alpha),
        "kR": gamma / (c_scale * gamma_t),
        "alpha_ratio": alpha / alpha_t,
        "Lambda_tilde": Lambda_t,
        "f1": f1,
    }
    return new_c, info


def state_S0(c: dict, zero: Any, one: Any) -> Any:
    mu = c["mu"]
    gamma = c["gamma"]
    nu = c["nu"]
    mR = c["mR"]
    p = c["p"]
    if mu == zero:
        return gamma / (gamma + nu)
    return mu * (gamma + mu + mR - p * (mu + mR)) / (mu * (gamma + mu + mR) + nu * (mu + mR))


def state_R0(c: dict, S0: Any) -> Any:
    return (c["mu"] * c["p"] + c["nu"] * S0) / (c["gamma"] + c["mu"] + c["mR"])


def rhs_city_typed(c: dict, S: Any, A: Any, I: Any, R: Any, force: Any, one: Any) -> Tuple[Any, Any, Any, Any]:
    mu = c["mu"]
    p = c["p"]
    nu = c["nu"]
    gamma = c["gamma"]
    alpha = c["alpha"]
    deltaA = c["deltaA"]
    deltaI = c["deltaI"]
    mA = c["mA"]
    mI = c["mI"]
    mR = c["mR"]
    dS = mu * (one - p) - force * S - (mu + nu) * S + gamma * R
    dA = force * S - (alpha + deltaA + mu + mA) * A
    dI = alpha * A - (deltaI + mu + mI) * I
    dR = mu * p + deltaA * A + deltaI * I + nu * S - (gamma + mu + mR) * R
    return dS, dA, dI, dR


def valid_city(c: dict, zero: Any, one: Any) -> bool:
    cond = (
        c["alpha"] > zero
        and c["deltaA"] >= zero
        and c["deltaI"] >= zero
        and c["gamma"] >= zero
        and c["nu"] >= zero
        and c["mu"] >= zero
        and zero <= c["p"] <= one
        and c["mA"] >= zero
        and c["mI"] >= zero
        and c["mR"] >= zero
        and c["deltaI"] + c["mu"] > zero
        and c["gamma"] + c["mu"] * (one - c["p"]) > zero
    )
    if c["mu"] == zero:
        cond = cond and (c["mA"] == zero and c["mI"] == zero and c["mR"] == zero)
    return cond


def ineq_I1(c: dict) -> bool:
    return c["deltaA"] * (c["alpha"] + c["deltaA"] + c["mA"]) <= c["deltaA"] * (c["deltaI"] + c["mI"]) + c["alpha"] * c["deltaI"]


def ineq_I2_old(c: dict) -> bool:
    return c["deltaA"] * c["gamma"] <= c["deltaA"] * (c["deltaI"] + c["mI"]) + c["alpha"] * c["deltaI"]


def ineq_I2_plus(c: dict) -> bool:
    return c["deltaA"] * (c["gamma"] + c["mR"]) <= c["deltaA"] * (c["deltaI"] + c["mI"]) + c["alpha"] * c["deltaI"]


def build_network_transform(cities: List[dict], betaA: List[List[Any]], betaI: List[List[Any]],
                            f1_list: List[Any], zero: Any, one: Any):
    """Transform all open cities with nu > 0, mR > 0, gamma > 0 in a mixed network."""
    n = len(cities)
    new_cities = []
    infos = []
    transformed_flags = []
    for i, c in enumerate(cities):
        if c["mu"] > zero and c["nu"] > zero and c["mR"] > zero and c["gamma"] > zero:
            nc, info = transform_city(c, f1_list[i], zero, one)
            new_cities.append(nc)
            infos.append(info)
            transformed_flags.append(True)
        else:
            new_cities.append(dict(c))
            infos.append({
                "c": one, "kI": one, "kR": one,
                "alpha_ratio": one, "Lambda_tilde": c["mu"], "f1": zero
            })
            transformed_flags.append(False)

    new_betaA = [[betaA[i][j] * infos[j]["c"] for j in range(n)] for i in range(n)]
    new_betaI = [[betaI[i][j] * infos[j]["c"] * infos[j]["alpha_ratio"] for j in range(n)] for i in range(n)]
    return new_cities, new_betaA, new_betaI, infos, transformed_flags


def next_gen(cities: List[dict], betaA: List[List[Any]], betaI: List[List[Any]],
             zero: Any, one: Any) -> List[List[Any]]:
    n = len(cities)
    S0s = [state_S0(c, zero, one) for c in cities]
    M = [[zero] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            cj = cities[j]
            rj = cj["alpha"] + cj["deltaA"] + cj["mu"] + cj["mA"]
            rhoj = cj["deltaI"] + cj["mu"] + cj["mI"]
            M[i][j] = S0s[i] * (betaA[i][j] / rj + betaI[i][j] * cj["alpha"] / (rj * rhoj))
    return M


def rand_frac(rng: random.Random, lo: int = 1, hi: int = 20, den_hi: int = 10,
              allow_zero: bool = False) -> Fraction:
    if allow_zero and rng.random() < 0.2:
        return Fraction(0)
    num = rng.randint(lo, hi)
    den = rng.randint(1, den_hi)
    return Fraction(num, den)


def rand_city_with_rational_f1(rng: random.Random, force_mR_le: bool = True,
                               eq_mA: bool = False, eq_mI: bool = False,
                               deltaA_zero: bool = False, deltaI_zero: bool = False,
                               p_mode: str = "random", exact_f1_eq_l1: bool = False) -> Tuple[dict, Fraction]:
    f1 = rand_frac(rng, 1, 10, 5)
    nu = f1 + rand_frac(rng, 1, 15, 5)
    mR = f1 + rand_frac(rng, 1, 15, 5)
    gamma = (nu - f1) * (mR - f1) / f1
    mu = rand_frac(rng, 1, 10, 5)
    alpha = rand_frac(rng, 1, 15, 5)
    deltaA = Fraction(0) if deltaA_zero else rand_frac(rng, 1, 15, 5)
    deltaI = Fraction(0) if deltaI_zero else rand_frac(rng, 1, 15, 5)

    if eq_mA:
        mA = mR
    elif force_mR_le:
        mA = mR + rand_frac(rng, 0, 15, 5)
    else:
        mA = rand_frac(rng, 0, 20, 5)

    if eq_mI:
        mI = mR
    elif force_mR_le:
        mI = mR + rand_frac(rng, 0, 15, 5)
    else:
        mI = rand_frac(rng, 0, 20, 5)

    if p_mode == "0":
        p = Fraction(0)
    elif p_mode == "1":
        p = Fraction(1)
    else:
        p = Fraction(rng.randint(0, 10), 10)

    if exact_f1_eq_l1 and deltaI > 0:
        # Choose mI so N(-f1) = 0 exactly, while checking alpha~ > 0 and f1 < rho_hat.
        gamma_t = gamma + mR - f1
        deltaA_t = deltaA * gamma / gamma_t
        alpha_t = (alpha + deltaA + mA) - f1 - deltaA_t
        if alpha_t > 0:
            deltaI_t = gamma * alpha * deltaI / (gamma_t * alpha_t)
            mI = f1 + deltaI_t - deltaI
            if mI < 0:
                # Raise alpha so deltaI_t >= deltaI - f1
                mA = mA + (deltaI - f1 + 1)
                alpha_t = (alpha + deltaA + mA) - f1 - deltaA_t
                deltaI_t = gamma * alpha * deltaI / (gamma_t * alpha_t)
                mI = f1 + deltaI_t - deltaI

    c = {
        "alpha": alpha, "deltaA": deltaA, "deltaI": deltaI, "gamma": gamma,
        "nu": nu, "mu": mu, "p": p, "mA": mA, "mI": mI, "mR": mR,
    }
    return c, f1


def verify_single_city_exact(c: dict, f1: Fraction, label: str) -> dict:
    """Exact Fraction verification of Lemma 1 and (M) on a single city."""
    zero, one = Fraction(0), Fraction(1)
    assert poly_D(f1, c["gamma"], c["mR"], c["nu"]) == zero, f"{label}: D(-f1) != 0"
    assert zero < f1 < min(c["nu"], c["mR"]), f"{label}: f1 not in (0, min(nu, mR))"

    rho_hat = c["deltaI"] + c["mI"]
    Nf1 = poly_N(f1, c["alpha"], c["deltaA"], c["deltaI"], c["gamma"], c["mA"], c["mI"], c["mR"])
    has_M = (f1 < rho_hat) and (Nf1 >= zero)

    nc, info = transform_city(c, f1, zero, one)

    # Check exact algebraic identities of the transformed parameters
    assert nc["mu"] + nc["nu"] == c["mu"] + c["nu"]
    assert nc["alpha"] + nc["deltaA"] + nc["mu"] + nc["mA"] == c["alpha"] + c["deltaA"] + c["mu"] + c["mA"]
    assert nc["deltaI"] + nc["mu"] + nc["mI"] == c["deltaI"] + c["mu"] + c["mI"]
    assert nc["gamma"] + nc["mu"] + nc["mR"] == c["gamma"] + c["mu"] + c["mR"]
    assert nc["gamma"] * nc["nu"] == c["gamma"] * c["nu"]
    assert nc["mR"] == zero and nc["mA"] == zero

    # Check validity and signs under (M)
    if has_M:
        assert nc["mu"] > zero and nc["nu"] > zero and nc["gamma"] > zero
        assert nc["alpha"] > zero
        assert nc["deltaA"] >= zero
        assert nc["mI"] >= zero
        if c["deltaI"] > zero:
            assert nc["deltaI"] > zero
        else:
            assert nc["deltaI"] == zero
        assert zero <= nc["p"] <= one
        assert info["c"] > zero and info["c"] < one
        assert valid_city(nc, zero, one), f"{label}: transformed city not Valid"

        # Check (I1) and (I2+) equivalence (exact!)
        assert ineq_I1(c) == ineq_I1(nc), f"{label}: (I1) mismatch"
        assert ineq_I2_plus(c) == ineq_I2_old(nc), f"{label}: (I2+) vs (I2_old~) mismatch"

    # Exact ODE RHS identity at a test point (even without (M) algebraically!)
    S, A, I, R = Fraction(7, 3), Fraction(5, 7), Fraction(11, 13), Fraction(2, 5)
    force = Fraction(17, 19)
    dS, dA, dI, dR = rhs_city_typed(c, S, A, I, R, force, one)

    ci = info["c"]
    kI = info["kI"]
    kR = info["kR"]
    S_h, A_h, I_h, R_h = S / ci, A / ci, I * kI, R * kR
    dS_h, dA_h, dI_h, dR_h = rhs_city_typed(nc, S_h, A_h, I_h, R_h, force, one)

    assert dS_h == dS / ci, f"{label}: dS mismatch"
    assert dA_h == dA / ci, f"{label}: dA mismatch"
    assert dI_h == dI * kI, f"{label}: dI mismatch"
    assert dR_h == dR * kR, f"{label}: dR mismatch"

    # Exact DFE state identity
    S0 = state_S0(c, zero, one)
    R0_s = state_R0(c, S0)
    S0_h = state_S0(nc, zero, one)
    R0_sh = state_R0(nc, S0_h)
    assert S0_h == S0 / ci, f"{label}: S0 mismatch"
    assert R0_sh == R0_s * kR, f"{label}: R0_state mismatch"

    return {
        "has_M": has_M, "Nf1": Nf1, "f1_lt_rho": f1 < rho_hat,
        "alpha_t": nc["alpha"], "mI_t": nc["mI"], "p_t": nc["p"], "c": ci,
        "I2_old_orig": ineq_I2_old(c), "I2_plus_orig": ineq_I2_plus(c),
        "I1_orig": ineq_I1(c),
    }


def run_exact_tests(rng: random.Random) -> None:
    print("=== 1. EXAKTE BRUCHRECHNUNG (fractions.Fraction, Fehler = 0) ===")

    # 1a. Random cities with mR <= mA and mR <= mI
    count_a = 500
    for k in range(count_a):
        c, f1 = rand_city_with_rational_f1(rng, force_mR_le=True, p_mode="random")
        assert valid_city(c, Fraction(0), Fraction(1))
        res = verify_single_city_exact(c, f1, f"rand_mR_le_{k}")
        assert res["has_M"] and res["Nf1"] > 0 and res["f1_lt_rho"], f"rand_mR_le_{k}: (M) failed!"
        assert res["mI_t"] > 0
    print(f"  [OK] {count_a} Zufallsstaedte mit mR <= mA, mR <= mI (p in [0,1]): (M) strikt, Valid, ODE, S0, R0, (I1)/(I2+) exakt.")

    # 1b. Boundary cases with exact Fraction
    boundary_specs = [
        ("mR = mA", dict(eq_mA=True)),
        ("mR = mI", dict(eq_mI=True)),
        ("mR = mA = mI", dict(eq_mA=True, eq_mI=True)),
        ("deltaA = 0", dict(deltaA_zero=True)),
        ("deltaA = 0, mR = mA = mI", dict(deltaA_zero=True, eq_mA=True, eq_mI=True)),
        ("p = 0", dict(p_mode="0")),
        ("p = 1", dict(p_mode="1")),
        ("p = 1, mR = mA = mI", dict(p_mode="1", eq_mA=True, eq_mI=True)),
        ("deltaI = 0, mR <= mA, mR <= mI", dict(deltaI_zero=True)),
        ("deltaI = 0, mR = mA = mI", dict(deltaI_zero=True, eq_mA=True, eq_mI=True)),
        ("deltaI = 0, deltaA = 0", dict(deltaI_zero=True, deltaA_zero=True)),
        ("deltaI = 0, p = 1", dict(deltaI_zero=True, p_mode="1")),
    ]
    for name, kw in boundary_specs:
        for k in range(50):
            c, f1 = rand_city_with_rational_f1(rng, force_mR_le=True, **kw)
            assert valid_city(c, Fraction(0), Fraction(1))
            res = verify_single_city_exact(c, f1, f"{name}_{k}")
            assert res["has_M"] and res["Nf1"] > 0 and res["f1_lt_rho"]
            assert res["mI_t"] > 0
            if kw.get("p_mode") == "1":
                assert res["p_t"] == Fraction(1)
            if kw.get("p_mode") == "0":
                assert res["p_t"] == Fraction(0)
                assert res["c"] == c["mu"] / (c["mu"] + f1)
            if kw.get("deltaA_zero"):
                assert res["I1_orig"] and res["I2_plus_orig"]
    print(f"  [OK] {len(boundary_specs)} x 50 = {len(boundary_specs)*50} exakte Randfaelle bestanden.")

    # 1c. Exact f1 = l1 (so N(-f1) = 0 and mI~ = 0, mR > mI or mR > mA possible)
    f1_eq_l1_count = 0
    for k in range(100):
        c, f1 = rand_city_with_rational_f1(rng, force_mR_le=False, exact_f1_eq_l1=True)
        if c["deltaI"] > 0 and c["mI"] >= 0:
            rho_hat = c["deltaI"] + c["mI"]
            if f1 < rho_hat and poly_N(f1, c["alpha"], c["deltaA"], c["deltaI"], c["gamma"], c["mA"], c["mI"], c["mR"]) == 0:
                res = verify_single_city_exact(c, f1, f"f1_eq_l1_{k}")
                assert res["has_M"] and res["mI_t"] == Fraction(0)
                assert not (c["mR"] <= c["mA"] and c["mR"] <= c["mI"])
                f1_eq_l1_count += 1
    assert f1_eq_l1_count > 20, f"Too few f1=l1 cases: {f1_eq_l1_count}"
    print(f"  [OK] {f1_eq_l1_count} exakte Faelle mit f1 = l1 (mI~ = 0, alle Todesfaelle weg) bestanden.")

    # 1d. Counterexample search / negative control: (I2_old) holds, (I2+) and (I1) fail!
    # Also check (M) violated when mR > mA or mR > mI.
    ce_I2 = None
    neg_M = 0
    for k in range(500):
        c, f1 = rand_city_with_rational_f1(rng, force_mR_le=False)
        res = verify_single_city_exact(c, f1, f"gen_{k}")
        if not res["has_M"]:
            neg_M += 1
            assert not (c["mR"] <= c["mA"] and c["mR"] <= c["mI"])
            assert (res["mI_t"] < 0) or (res["alpha_t"] <= 0)
    # Explicit exact witness for I2_old True, I2+ False, I1 False with mR <= mA and mR <= mI
    w = {
        "alpha": Fraction(1), "deltaA": Fraction(2), "deltaI": Fraction(1),
        "gamma": Fraction(3), "nu": Fraction(4), "mu": Fraction(1),
        "p": Fraction(0), "mA": Fraction(10), "mI": Fraction(2), "mR": Fraction(2),
    }
    assert w["mR"] <= w["mA"] and w["mR"] <= w["mI"]
    assert not ineq_I1(w) and ineq_I2_old(w) and not ineq_I2_plus(w)
    with localcontext() as ctx:
        ctx.prec = 100
        wd = {k: Decimal(v.numerator) / Decimal(v.denominator) for k, v in w.items()}
        f1_w = f1_decimal(wd["gamma"], wd["mR"], wd["nu"])
        nwd, _ = transform_city(wd, f1_w, Decimal(0), Decimal(1))
        assert not ineq_I1(nwd) and not ineq_I2_old(nwd)
    print(f"  [OK] Negativkontrolle: {neg_M}/500 allgemeine Staedte verletzen (M) -> mI~ < 0 oder alpha~ <= 0.")
    print("  [OK] Expliziter Zeuge (alpha=1, deltaA=2, deltaI=1, gamma=3, nu=4, mA=10, mI=2, mR=2):")
    print("       altes (I2) wahr, (I1) falsch, (I2+) falsch -> nach Umrechnung verfehlt die Stadt beide Lean-Ungleichungen.")

    # 1e. Explicit check of gamma=0 (lifelong immunity), nu=0, mR=0, deltaI=0 edge cases for (M)
    # Check f1 <= l1 vs (f1 < rho_hat and N(-f1) >= 0)!
    # Case: gamma=0, nu=3, mR=2, mA=2, mI=2, deltaI=0, alpha=1, deltaA=1:
    #   f1 = min(3,2) = 2, rho_hat = 0+2 = 2, l1 = min(2, 4, 2) = 2.
    #   So f1 <= l1 is TRUE (2 <= 2), while f1 < rho_hat is FALSE (2 < 2)!
    assert poly_D(Fraction(2), Fraction(0), Fraction(2), Fraction(3)) == 0
    assert poly_N(Fraction(2), Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(2), Fraction(2), Fraction(2)) == 0
    # Case: nu=0, mR=2, mA=2, mI=0, deltaI=0, gamma=1, alpha=1, deltaA=1:
    #   f1 = 0, rho_hat = 0, N(0) = 0, l1 = 0. f1 <= l1 TRUE, f1 < rho_hat FALSE!
    assert poly_D(Fraction(0), Fraction(1), Fraction(2), Fraction(0)) == 0
    assert poly_N(Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(2), Fraction(0), Fraction(2)) == 0
    # Case: mR=0, mA=0, mI=0, deltaI=0, gamma=1, nu=1, alpha=1, deltaA=1:
    #   f1 = 0, rho_hat = 0, N(0) = 0, l1 = 0. f1 <= l1 TRUE, f1 < rho_hat FALSE!
    assert poly_D(Fraction(0), Fraction(1), Fraction(0), Fraction(1)) == 0
    assert poly_N(Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)) == 0
    # Case: deltaI=0, nu>0, mR>0, gamma>0, mR<=mA, mI=0 (< f1): alpha~ > 0, mI~ < 0
    c_di0, f1_di0 = rand_city_with_rational_f1(rng, force_mR_le=True, deltaI_zero=True)
    c_di0["mI"] = Fraction(0)  # violates mR <= mI
    nc_di0, _ = transform_city(c_di0, f1_di0, Fraction(0), Fraction(1))
    assert nc_di0["alpha"] > 0 and nc_di0["mI"] == -f1_di0 < 0
    print("  [OK] Randfaelle fuer Equivalenz (f1 <= l1) vs (f1 < rho_hat & N(-f1) >= 0) bei deltaI=0 geprueft:")
    print("       Bei deltaI=0 und rho_hat = f1 (z.B. gamma=0, nu>=mR=mI oder nu*mR=0, mI=0) gilt f1 <= l1, aber nicht f1 < rho_hat.")
    print("       Bei deltaI=0, gamma>0, nu>0, mR>0, mR<=mA, mI=0 gilt alpha~ > 0, aber mI~ = -f1 < 0.")

    # 1f. Exact equality (I1) and (I2+) cases
    for mode in ("I1_eq", "I2plus_eq"):
        checked = 0
        for k in range(100):
            c, f1 = rand_city_with_rational_f1(rng, force_mR_le=True, p_mode="random")
            if c["deltaA"] == 0 or c["deltaI"] == 0:
                continue
            if mode == "I1_eq":
                # deltaA*(alpha + deltaA + mA - deltaI - mI) = alpha*deltaI
                # Adjust mA if needed
                rhs = c["alpha"] * c["deltaI"] / c["deltaA"] + c["deltaI"] + c["mI"] - c["alpha"] - c["deltaA"]
                if rhs >= c["mR"]:
                    c["mA"] = rhs
                    res = verify_single_city_exact(c, f1, f"{mode}_{k}")
                    assert res["I1_orig"]
                    checked += 1
            else:
                rhs = c["alpha"] * c["deltaI"] / c["deltaA"] + c["deltaI"] + c["mI"] - c["mR"]
                if rhs > 0:
                    # Recompute nu so f1 stays valid and < mR
                    c["gamma"] = rhs
                    c["nu"] = c["gamma"] * f1 / (c["mR"] - f1) + f1
                    res = verify_single_city_exact(c, f1, f"{mode}_{k}")
                    assert res["I2_plus_orig"]
                    checked += 1
        assert checked > 10, f"Too few {mode}: {checked}"
        print(f"  [OK] {checked} exakte Gleichheitsfaelle fuer {mode} bestanden.")

    # 1g. Mixed networks with exact Fraction arithmetic (n = 1..5)
    zero, one = Fraction(0), Fraction(1)
    net_count = 200
    for k in range(net_count):
        n = rng.randint(1, 5)
        cities = []
        f1s = []
        for i in range(n):
            kind = rng.choice(["closed", "nodeath", "gamma0", "nu0", "mR0", "trans_p0", "trans_p1", "trans_p", "trans_eq", "trans_dI0"])
            if kind == "closed":
                c = {
                    "alpha": rand_frac(rng), "deltaA": rand_frac(rng, allow_zero=True),
                    "deltaI": rand_frac(rng), "gamma": rand_frac(rng, allow_zero=True),
                    "nu": rand_frac(rng, allow_zero=True), "mu": zero,
                    "p": Fraction(rng.randint(0, 10), 10),
                    "mA": zero, "mI": zero, "mR": zero,
                }
                if c["gamma"] == zero:
                    c["gamma"] = rand_frac(rng)
                f1 = zero
            elif kind == "nodeath":
                g = rand_frac(rng, allow_zero=True)
                c = {
                    "alpha": rand_frac(rng), "deltaA": rand_frac(rng, allow_zero=True),
                    "deltaI": rand_frac(rng, allow_zero=True), "gamma": g,
                    "nu": rand_frac(rng, allow_zero=True), "mu": rand_frac(rng),
                    "p": Fraction(rng.randint(0, 9 if g == zero else 10), 10),
                    "mA": zero, "mI": zero, "mR": zero,
                }
                f1 = zero
            elif kind == "gamma0":
                c = {
                    "alpha": rand_frac(rng), "deltaA": rand_frac(rng, allow_zero=True),
                    "deltaI": rand_frac(rng), "gamma": zero,
                    "nu": rand_frac(rng), "mu": rand_frac(rng),
                    "p": Fraction(rng.randint(0, 9), 10),  # need renewal > 0
                    "mA": rand_frac(rng), "mI": rand_frac(rng), "mR": rand_frac(rng),
                }
                f1 = zero
            elif kind == "nu0":
                c = {
                    "alpha": rand_frac(rng), "deltaA": rand_frac(rng, allow_zero=True),
                    "deltaI": rand_frac(rng), "gamma": rand_frac(rng),
                    "nu": zero, "mu": rand_frac(rng),
                    "p": Fraction(rng.randint(0, 10), 10),
                    "mA": rand_frac(rng), "mI": rand_frac(rng), "mR": rand_frac(rng),
                }
                f1 = zero
            elif kind == "mR0":
                c = {
                    "alpha": rand_frac(rng), "deltaA": rand_frac(rng, allow_zero=True),
                    "deltaI": rand_frac(rng), "gamma": rand_frac(rng),
                    "nu": rand_frac(rng), "mu": rand_frac(rng),
                    "p": Fraction(rng.randint(0, 10), 10),
                    "mA": rand_frac(rng), "mI": rand_frac(rng), "mR": zero,
                }
                f1 = zero
            elif kind == "trans_p0":
                c, f1 = rand_city_with_rational_f1(rng, force_mR_le=True, p_mode="0")
            elif kind == "trans_p1":
                c, f1 = rand_city_with_rational_f1(rng, force_mR_le=True, p_mode="1")
            elif kind == "trans_eq":
                c, f1 = rand_city_with_rational_f1(rng, force_mR_le=True, eq_mA=True, eq_mI=True)
            elif kind == "trans_dI0":
                c, f1 = rand_city_with_rational_f1(rng, force_mR_le=True, deltaI_zero=True)
            else:
                c, f1 = rand_city_with_rational_f1(rng, force_mR_le=True, p_mode="random")
            assert valid_city(c, zero, one), f"Invalid input city {kind}: {c}"
            cities.append(c)
            f1s.append(f1)

        # Ensure strongly connected coupling matrix (ring + random edges)
        betaA = [[zero] * n for _ in range(n)]
        betaI = [[zero] * n for _ in range(n)]
        for i in range(n):
            j = (i + 1) % n
            if rng.random() < 0.7:
                betaA[i][j] = rand_frac(rng)
            if rng.random() < 0.7 or betaA[i][j] == zero:
                betaI[i][j] = rand_frac(rng)
        for i in range(n):
            for j in range(n):
                if rng.random() < 0.35:
                    betaA[i][j] = rand_frac(rng)
                if rng.random() < 0.35:
                    betaI[i][j] = rand_frac(rng)
        assert is_irreducible([[betaA[i][j] + betaI[i][j] for j in range(n)] for i in range(n)])

        ncities, nbetaA, nbetaI, infos, flags = build_network_transform(cities, betaA, betaI, f1s, zero, one)

        # Check Valid & irreducibility
        for i in range(n):
            assert valid_city(ncities[i], zero, one), f"Net {k}, city {i}: invalid transformed city"
        for i in range(n):
            for j in range(n):
                assert nbetaA[i][j] >= zero and nbetaI[i][j] >= zero
                assert (nbetaA[i][j] > zero) == (betaA[i][j] > zero)
                assert (nbetaI[i][j] > zero) == (betaI[i][j] > zero)
        assert is_irreducible([[nbetaA[i][j] + nbetaI[i][j] for j in range(n)] for i in range(n)])

        # Check DFE & nextGen similarity & charpoly
        M = next_gen(cities, betaA, betaI, zero, one)
        Mt = next_gen(ncities, nbetaA, nbetaI, zero, one)
        for i in range(n):
            S0 = state_S0(cities[i], zero, one)
            R0s = state_R0(cities[i], S0)
            S0t = state_S0(ncities[i], zero, one)
            R0st = state_R0(ncities[i], S0t)
            assert S0t == S0 / infos[i]["c"]
            assert R0st == R0s * infos[i]["kR"]
            for j in range(n):
                assert Mt[i][j] == M[i][j] * infos[j]["c"] / infos[i]["c"], f"Net {k}: nextGen similarity failed"

        # Exact charpoly equality: evaluate at n+1 distinct points 0, 1, ..., n
        for lam_int in range(n + 1):
            lam = Fraction(lam_int)
            assert eval_charpoly(M, lam, zero, one) == eval_charpoly(Mt, lam, zero, one), f"Net {k}: charpoly mismatch"

        # Exact RHS equality at random admissible state (closed cities sum to 1)
        S, A, I, R = [], [], [], []
        for i in range(n):
            if cities[i]["mu"] == zero:
                vals = [rand_frac(rng, 0, 10, 5) for _ in range(4)]
                tot = sum(vals)
                if tot == zero:
                    vals = [one, zero, zero, zero]
                    tot = one
                S.append(vals[0] / tot)
                A.append(vals[1] / tot)
                I.append(vals[2] / tot)
                R.append(vals[3] / tot)
            else:
                S.append(rand_frac(rng, 0, 15, 5))
                A.append(rand_frac(rng, 0, 15, 5))
                I.append(rand_frac(rng, 0, 15, 5))
                R.append(rand_frac(rng, 0, 15, 5))

        Sh = [S[i] / infos[i]["c"] for i in range(n)]
        Ah = [A[i] / infos[i]["c"] for i in range(n)]
        Ih = [I[i] * infos[i]["kI"] for i in range(n)]
        Rh = [R[i] * infos[i]["kR"] for i in range(n)]

        # Admissible check for closed cities
        for i in range(n):
            assert Sh[i] >= zero and Ah[i] >= zero and Ih[i] >= zero and Rh[i] >= zero
            if ncities[i]["mu"] == zero:
                assert Sh[i] + Ah[i] + Ih[i] + Rh[i] == one

        for i in range(n):
            fi = sum(betaA[i][j] * A[j] + betaI[i][j] * I[j] for j in range(n))
            fih = sum(nbetaA[i][j] * Ah[j] + nbetaI[i][j] * Ih[j] for j in range(n))
            assert fi == fih, f"Net {k}, city {i}: force mismatch"
            dS, dA, dI, dR = rhs_city_typed(cities[i], S[i], A[i], I[i], R[i], fi, one)
            dSh, dAh, dIh, dRh = rhs_city_typed(ncities[i], Sh[i], Ah[i], Ih[i], Rh[i], fih, one)
            assert dSh == dS / infos[i]["c"]
            assert dAh == dA / infos[i]["c"]
            assert dIh == dI * infos[i]["kI"]
            assert dRh == dR * infos[i]["kR"]

    print(f"  [OK] {net_count} gemischte Zufallsnetze (n=1..5, inkl. geschlossener Staedte, p=0, p=1, deltaI=0, mR=mA=mI):")
    print("       Valid, Irreduzibilitaet, S0, R0, nextGen = D^-1 M D, charpoly, force und alle 4n ODEs exakt gleich.")


def run_decimal_tests(rng: random.Random) -> None:
    print("\n=== 2. HOCHPRAEZISION (Decimal, 100 Stellen, irrationale f1) ===")
    with localcontext() as ctx:
        ctx.prec = 100
        zero, one = Decimal(0), Decimal(1)

        def rand_dec_log(lo_exp: float = -6.0, hi_exp: float = 6.0) -> Decimal:
            e = rng.uniform(lo_exp, hi_exp)
            val = Decimal(str(10.0 ** e))
            return val

        max_D_res = Decimal(0)
        max_sum_res = Decimal(0)
        max_rhs_rel = Decimal(0)
        max_s0_rel = Decimal(0)
        max_ng_rel = Decimal(0)
        max_cp_rel = Decimal(0)
        min_mI_t = None
        min_alpha_t = None

        # 2a. 1000 random single-city cases with wide log-uniform scales
        n_single = 1000
        for k in range(n_single):
            alpha = rand_dec_log()
            deltaA = zero if (k % 10 == 0) else rand_dec_log()
            deltaI = rand_dec_log()
            gamma = rand_dec_log()
            nu = rand_dec_log()
            mu = rand_dec_log()
            mR = rand_dec_log()
            mode = k % 5
            if mode == 0:
                mA = mR
                mI = mR
            elif mode == 1:
                mA = mR
                mI = mR + rand_dec_log()
            elif mode == 2:
                mA = mR + rand_dec_log()
                mI = mR
            else:
                mA = mR * Decimal(str(1.0 + abs(rng.gauss(0, 1)) * 10 ** rng.uniform(-6, 2)))
                mI = mR * Decimal(str(1.0 + abs(rng.gauss(0, 1)) * 10 ** rng.uniform(-6, 2)))
            p = zero if (k % 7 == 0) else (one if (k % 7 == 1) else Decimal(str(rng.random())))

            c = {
                "alpha": alpha, "deltaA": deltaA, "deltaI": deltaI, "gamma": gamma,
                "nu": nu, "mu": mu, "p": p, "mA": mA, "mI": mI, "mR": mR,
            }
            f1 = f1_decimal(gamma, mR, nu)
            d_res = abs(poly_D(f1, gamma, mR, nu)) / max(gamma * nu, mR * nu, f1 * f1)
            max_D_res = max(max_D_res, d_res)

            assert zero < f1 < min(nu, mR)
            assert f1 < deltaI + mI
            assert poly_N(f1, alpha, deltaA, deltaI, gamma, mA, mI, mR) > zero

            nc, info = transform_city(c, f1, zero, one)
            assert nc["alpha"] > zero and nc["mI"] > zero and nc["gamma"] > zero and nc["nu"] > zero
            assert zero <= nc["p"] <= one and zero < info["c"] < one
            if min_mI_t is None or nc["mI"] < min_mI_t:
                min_mI_t = nc["mI"]
            if min_alpha_t is None or nc["alpha"] < min_alpha_t:
                min_alpha_t = nc["alpha"]

            # Sum preservation
            for a_val, b_val in [
                (nc["mu"] + nc["nu"], c["mu"] + c["nu"]),
                (nc["alpha"] + nc["deltaA"] + nc["mu"] + nc["mA"], c["alpha"] + c["deltaA"] + c["mu"] + c["mA"]),
                (nc["deltaI"] + nc["mu"] + nc["mI"], c["deltaI"] + c["mu"] + c["mI"]),
                (nc["gamma"] + nc["mu"] + nc["mR"], c["gamma"] + c["mu"] + c["mR"]),
                (nc["gamma"] * nc["nu"], c["gamma"] * c["nu"]),
            ]:
                max_sum_res = max(max_sum_res, abs(a_val - b_val) / max(abs(b_val), Decimal("1e-300")))

            # RHS preservation
            S, A, I, R = rand_dec_log(-3, 3), rand_dec_log(-3, 3), rand_dec_log(-3, 3), rand_dec_log(-3, 3)
            force = rand_dec_log(-3, 3)
            dS, dA, dI, dR = rhs_city_typed(c, S, A, I, R, force, one)
            ci, kI, kR = info["c"], info["kI"], info["kR"]
            dSh, dAh, dIh, dRh = rhs_city_typed(nc, S / ci, A / ci, I * kI, R * kR, force, one)
            for lhs, rhs, scale in [
                (dSh, dS / ci, max(abs(dS / ci), (c["mu"] + c["nu"] + force) * (S / ci) + c["gamma"] * R / ci)),
                (dAh, dA / ci, max(abs(dA / ci), (c["alpha"] + c["deltaA"] + c["mu"] + c["mA"]) * (A / ci) + force * (S / ci))),
                (dIh, dI * kI, max(abs(dI * kI), (c["deltaI"] + c["mu"] + c["mI"]) * (I * kI) + nc["alpha"] * (A / ci))),
                (dRh, dR * kR, max(abs(dR * kR), (c["gamma"] + c["mu"] + c["mR"]) * (R * kR) + nc["mu"] * nc["p"])),
            ]:
                max_rhs_rel = max(max_rhs_rel, abs(lhs - rhs) / scale)

            # S0 preservation
            S0 = state_S0(c, zero, one)
            S0h = state_S0(nc, zero, one)
            max_s0_rel = max(max_s0_rel, abs(S0h - S0 / ci) / (S0 / ci))

            # (I1) and (I2+) checks (with tolerance 1e-80 only for near-exact ties, assert no real mismatch)
            def margin_I1(cc):
                return (cc["deltaA"] * (cc["deltaI"] + cc["mI"]) + cc["alpha"] * cc["deltaI"]
                        - cc["deltaA"] * (cc["alpha"] + cc["deltaA"] + cc["mA"]))
            def margin_I2p(cc):
                return (cc["deltaA"] * (cc["deltaI"] + cc["mI"]) + cc["alpha"] * cc["deltaI"]
                        - cc["deltaA"] * (cc["gamma"] + cc["mR"]))
            def margin_I2o(cc):
                return (cc["deltaA"] * (cc["deltaI"] + cc["mI"]) + cc["alpha"] * cc["deltaI"]
                        - cc["deltaA"] * cc["gamma"])
            ratio = c["gamma"] / nc["gamma"]
            m1_lhs = margin_I1(nc)
            m1_rhs = margin_I1(c) * ratio
            scale1 = max(abs(m1_rhs), c["alpha"] * c["deltaI"] * ratio, Decimal("1e-300"))
            assert abs(m1_lhs - m1_rhs) / scale1 < Decimal("1e-85")
            m2_lhs = margin_I2o(nc)
            m2_rhs = margin_I2p(c) * ratio
            scale2 = max(abs(m2_rhs), c["alpha"] * c["deltaI"] * ratio, Decimal("1e-300"))
            assert abs(m2_lhs - m2_rhs) / scale2 < Decimal("1e-85")

        # 2b. 200 random mixed networks (n = 2..5)
        n_nets = 200
        for k in range(n_nets):
            n = rng.randint(2, 5)
            cities = []
            f1s = []
            for i in range(n):
                kind = rng.choice(["closed", "nodeath", "trans", "trans_p1", "trans_eq", "nu0", "mR0", "gamma0"])
                if kind == "closed":
                    c = {
                        "alpha": rand_dec_log(-3, 3), "deltaA": rand_dec_log(-3, 3),
                        "deltaI": rand_dec_log(-3, 3), "gamma": rand_dec_log(-3, 3),
                        "nu": rand_dec_log(-3, 3), "mu": zero, "p": Decimal("0.3"),
                        "mA": zero, "mI": zero, "mR": zero,
                    }
                    f1 = zero
                elif kind == "nodeath":
                    c = {
                        "alpha": rand_dec_log(-3, 3), "deltaA": rand_dec_log(-3, 3),
                        "deltaI": rand_dec_log(-3, 3), "gamma": rand_dec_log(-3, 3),
                        "nu": rand_dec_log(-3, 3), "mu": rand_dec_log(-3, 3),
                        "p": Decimal(str(rng.random())), "mA": zero, "mI": zero, "mR": zero,
                    }
                    f1 = zero
                elif kind == "nu0":
                    c = {
                        "alpha": rand_dec_log(-3, 3), "deltaA": rand_dec_log(-3, 3),
                        "deltaI": rand_dec_log(-3, 3), "gamma": rand_dec_log(-3, 3),
                        "nu": zero, "mu": rand_dec_log(-3, 3), "p": Decimal(str(rng.random())),
                        "mA": rand_dec_log(-3, 3), "mI": rand_dec_log(-3, 3), "mR": rand_dec_log(-3, 3),
                    }
                    f1 = zero
                elif kind == "mR0":
                    c = {
                        "alpha": rand_dec_log(-3, 3), "deltaA": rand_dec_log(-3, 3),
                        "deltaI": rand_dec_log(-3, 3), "gamma": rand_dec_log(-3, 3),
                        "nu": rand_dec_log(-3, 3), "mu": rand_dec_log(-3, 3), "p": Decimal(str(rng.random())),
                        "mA": rand_dec_log(-3, 3), "mI": rand_dec_log(-3, 3), "mR": zero,
                    }
                    f1 = zero
                elif kind == "gamma0":
                    c = {
                        "alpha": rand_dec_log(-3, 3), "deltaA": rand_dec_log(-3, 3),
                        "deltaI": rand_dec_log(-3, 3), "gamma": zero, "nu": rand_dec_log(-3, 3),
                        "mu": rand_dec_log(-3, 3), "p": Decimal(str(rng.uniform(0, 0.99))),
                        "mA": rand_dec_log(-3, 3), "mI": rand_dec_log(-3, 3), "mR": rand_dec_log(-3, 3),
                    }
                    f1 = zero
                else:
                    mR = rand_dec_log(-4, 4)
                    if kind == "trans_eq":
                        mA, mI = mR, mR
                    else:
                        mA = mR + rand_dec_log(-4, 4)
                        mI = mR + rand_dec_log(-4, 4)
                    p = one if kind == "trans_p1" else Decimal(str(rng.random()))
                    c = {
                        "alpha": rand_dec_log(-4, 4), "deltaA": rand_dec_log(-4, 4),
                        "deltaI": rand_dec_log(-4, 4), "gamma": rand_dec_log(-4, 4),
                        "nu": rand_dec_log(-4, 4), "mu": rand_dec_log(-4, 4),
                        "p": p, "mA": mA, "mI": mI, "mR": mR,
                    }
                    f1 = f1_decimal(c["gamma"], c["mR"], c["nu"])
                cities.append(c)
                f1s.append(f1)

            betaA = [[rand_dec_log(-3, 3) if (i != j or rng.random() < 0.5) else zero for j in range(n)] for i in range(n)]
            betaI = [[rand_dec_log(-3, 3) if rng.random() < 0.7 else zero for j in range(n)] for i in range(n)]
            ncities, nbetaA, nbetaI, infos, _ = build_network_transform(cities, betaA, betaI, f1s, zero, one)
            M = next_gen(cities, betaA, betaI, zero, one)
            Mt = next_gen(ncities, nbetaA, nbetaI, zero, one)
            for i in range(n):
                for j in range(n):
                    expected = M[i][j] * infos[j]["c"] / infos[i]["c"]
                    if expected > zero:
                        max_ng_rel = max(max_ng_rel, abs(Mt[i][j] - expected) / expected)

            # Check charpoly at several values of lambda
            norm_est = max(sum(M[i]) for i in range(n))
            for factor in [Decimal("0"), Decimal("0.5"), Decimal("1.0"), Decimal("1.7"), Decimal("3.1")]:
                lam = norm_est * factor
                p1 = eval_charpoly(M, lam, zero, one)
                p2 = eval_charpoly(Mt, lam, zero, one)
                scale = max(abs(p1), abs(p2), norm_est ** n * Decimal("1e-20"))
                max_cp_rel = max(max_cp_rel, abs(p1 - p2) / scale)

        print(f"  [OK] {n_single} Zufallsstaedte (Skala 10^-6..10^6, inkl. Randgleichheit, deltaA=0, p=0/1):")
        print(f"       max rel. Residuum D(-f1):       {max_D_res:.3e}")
        print(f"       max rel. Residuum Summen:       {max_sum_res:.3e}")
        print(f"       max rel. Residuum ODE-RHS:      {max_rhs_rel:.3e}")
        print(f"       max rel. Residuum S0:           {max_s0_rel:.3e}")
        print(f"       min alpha~: {min_alpha_t:.3e}, min mI~: {min_mI_t:.3e}")
        print(f"  [OK] {n_nets} gemischte Zufallsnetze (n=2..5):")
        print(f"       max rel. Residuum nextGen-Aehn.: {max_ng_rel:.3e}")
        print(f"       max rel. Residuum charpoly(M):   {max_cp_rel:.3e}")


def run_trajectory_rk4_check() -> None:
    """
    Numerical ODE integration check (RK4, float64) on a mixed 3-city network:
      City 0: open, transformed, p = 0.4, mR = mA = mI (boundary!)
      City 1: open, transformed, p = 1.0, mR < mA, mR < mI
      City 2: closed (mu = 0, untouched)
    Compares T(u(t)) against integrating the transformed ODEs from T(u(0)).
    """
    print("\n=== 3. NUMERISCHER VERLAUFSTEST (RK4, float64, gemischtes 3-Staedte-Netz) ===")
    cities = [
        {"alpha": 1.3, "deltaA": 0.7, "deltaI": 0.5, "gamma": 0.8, "nu": 1.1, "mu": 0.2,
         "p": 0.4, "mA": 0.6, "mI": 0.6, "mR": 0.6},
        {"alpha": 0.9, "deltaA": 1.2, "deltaI": 0.4, "gamma": 0.5, "nu": 2.0, "mu": 0.15,
         "p": 1.0, "mA": 1.0, "mI": 0.7, "mR": 0.3},
        {"alpha": 1.0, "deltaA": 0.5, "deltaI": 0.8, "gamma": 0.6, "nu": 0.4, "mu": 0.0,
         "p": 0.0, "mA": 0.0, "mI": 0.0, "mR": 0.0},
    ]
    betaA = [[0.2, 0.8, 0.1], [0.5, 0.1, 0.6], [0.9, 0.0, 0.3]]
    betaI = [[0.4, 0.0, 0.7], [0.3, 0.5, 0.2], [0.1, 0.8, 0.4]]

    with localcontext() as ctx:
        ctx.prec = 100
        f1s = [
            float(f1_decimal(Decimal(str(c["gamma"])), Decimal(str(c["mR"])), Decimal(str(c["nu"]))))
            for c in cities
        ]
    ncities, nbetaA, nbetaI, infos, flags = build_network_transform(cities, betaA, betaI, f1s, 0.0, 1.0)

    def net_rhs(cs, bA, bI, y):
        n = len(cs)
        out = [0.0] * (4 * n)
        for i in range(n):
            Si, Ai, Ii, Ri = y[4*i:4*i+4]
            fi = sum(bA[i][j] * y[4*j+1] + bI[i][j] * y[4*j+2] for j in range(n))
            out[4*i:4*i+4] = list(rhs_city_typed(cs[i], Si, Ai, Ii, Ri, fi, 1.0))
        return out

    def rk4_step(cs, bA, bI, y, dt):
        k1 = net_rhs(cs, bA, bI, y)
        y2 = [y[m] + 0.5 * dt * k1[m] for m in range(len(y))]
        k2 = net_rhs(cs, bA, bI, y2)
        y3 = [y[m] + 0.5 * dt * k2[m] for m in range(len(y))]
        k3 = net_rhs(cs, bA, bI, y3)
        y4 = [y[m] + dt * k3[m] for m in range(len(y))]
        k4 = net_rhs(cs, bA, bI, y4)
        return [y[m] + (dt / 6.0) * (k1[m] + 2*k2[m] + 2*k3[m] + k4[m]) for m in range(len(y))]

    def apply_T(y):
        out = []
        for i in range(len(cities)):
            S, A, I, R = y[4*i:4*i+4]
            ci = infos[i]["c"]
            out.extend([S / ci, A / ci, I * infos[i]["kI"], R * infos[i]["kR"]])
        return out

    y0 = [0.7, 0.2, 0.1, 0.3,  0.5, 0.3, 0.2, 0.4,  0.6, 0.15, 0.1, 0.15]
    y = y0[:]
    yt = apply_T(y0)
    dt = 0.005
    steps = 4000  # T_end = 20.0
    max_diff = 0.0
    for _ in range(steps):
        y = rk4_step(cities, betaA, betaI, y, dt)
        yt = rk4_step(ncities, nbetaA, nbetaI, yt, dt)
        Ty = apply_T(y)
        for a_val, b_val in zip(Ty, yt):
            max_diff = max(max_diff, abs(a_val - b_val))

    print(f"  [OK] Transformierte Staedte: {flags}, f1 = {[round(x, 6) for x in f1s]}")
    print(f"       c_i = {[round(info['c'], 6) for info in infos]}")
    print(f"       max |T(u(t)) - u~(t)| auf t in [0, 20] (dt=0.005, RK4): {max_diff:.3e}")


def run_extreme_edge_search(rng: random.Random) -> None:
    """
    Targeted search for counterexamples at extreme parameter ratios
    (e.g. mR = mA = mI, tiny gamma, huge nu, tiny deltaI, tiny mu, tiny alpha).
    """
    print("\n=== 4. GEZIELTE RANDSUCHE NACH GEGENBEISPIELEN (Decimal, 100 Stellen) ===")
    with localcontext() as ctx:
        ctx.prec = 100
        zero, one = Decimal(0), Decimal(1)

        configs = [
            ("tiny gamma, huge nu, mR=mA=mI", dict(gamma=Decimal("1e-20"), nu=Decimal("1e20"), mR=Decimal("1"), mA=Decimal("1"), mI=Decimal("1"), alpha=Decimal("1e-10"), deltaA=Decimal("1e10"), deltaI=Decimal("1e-10"), mu=Decimal("1e-15"), p=Decimal("1"))),
            ("tiny mR, huge gamma, mR=mA=mI", dict(gamma=Decimal("1e20"), nu=Decimal("1e-20"), mR=Decimal("1e-20"), mA=Decimal("1e-20"), mI=Decimal("1e-20"), alpha=Decimal("1e-20"), deltaA=Decimal("1e20"), deltaI=Decimal("1e-20"), mu=Decimal("1e-20"), p=Decimal("0"))),
            ("huge mR=mA=mI, tiny alpha, tiny deltaI", dict(gamma=Decimal("1e-10"), nu=Decimal("1e15"), mR=Decimal("1e10"), mA=Decimal("1e10"), mI=Decimal("1e10"), alpha=Decimal("1e-15"), deltaA=Decimal("1e15"), deltaI=Decimal("1e-15"), mu=Decimal("1e-15"), p=Decimal("1"))),
            ("deltaA=0, mR=mA=mI, p=1, huge nu", dict(gamma=Decimal("1e-15"), nu=Decimal("1e25"), mR=Decimal("1e5"), mA=Decimal("1e5"), mI=Decimal("1e5"), alpha=Decimal("1e-10"), deltaA=Decimal("0"), deltaI=Decimal("1e-15"), mu=Decimal("1e-12"), p=Decimal("1"))),
            ("mR=mA=mI, deltaI=0, tiny gamma, huge nu", dict(gamma=Decimal("1e-15"), nu=Decimal("1e25"), mR=Decimal("1e5"), mA=Decimal("1e5"), mI=Decimal("1e5"), alpha=Decimal("1e-10"), deltaA=Decimal("1e10"), deltaI=Decimal("0"), mu=Decimal("1e-12"), p=Decimal("1"))),
        ]
        for label, c in configs:
            f1 = f1_decimal(c["gamma"], c["mR"], c["nu"])
            nc, info = transform_city(c, f1, zero, one)
            assert zero < f1 < min(c["nu"], c["mR"]), f"{label}: f1 bound failed"
            assert nc["alpha"] > zero, f"{label}: alpha~ <= 0"
            assert nc["mI"] > zero, f"{label}: mI~ <= 0"
            assert nc["gamma"] > zero and nc["nu"] > zero and nc["mu"] > zero
            assert zero <= nc["p"] <= one
            assert zero < info["c"] < one
            print(f"  [OK] {label}:")
            print(f"       mR - f1 = {(c['mR'] - f1):.3e}, alpha~ = {nc['alpha']:.3e}, mI~ = {nc['mI']:.3e}, c = {info['c']:.3e}")


def main() -> int:
    rng = random.Random(20261225)
    run_exact_tests(rng)
    run_decimal_tests(rng)
    run_trajectory_rk4_check()
    run_extreme_edge_search(rng)
    print("\nFERTIG: Kein Gegenbeispiel zu Lemma 1 oder der Netzsatz-Umrechnung gefunden.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

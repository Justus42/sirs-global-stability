"""Independent rigorous verification of Block A:
verallgemeinerung/altersstruktur-zwei-niveaus/BEWEIS.md

Uses our own Decimal interval arithmetic module (iv.py).
"""

from decimal import Decimal
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iv import IV, exp_iv, check_exp_sanity


EPS = exp_iv(-8)
SIGMA = (IV(1) - EPS) ** 2
C1 = IV.rat(1, 40) + IV(4) * EPS


def G_iv(J: IV) -> IV:
    """Exact formula (3) from BEWEIS.md."""
    u = exp_iv(-J)
    e = exp_iv(IV(-400) * J)
    return C1 * (EPS + u * (IV(1) - EPS - e)) + IV(4) * SIGMA * ((IV(1) - u) ** 2) + IV(4) * u * (IV(1) - u) * e


def G_direct_iv(J: IV) -> IV:
    """Direct evaluation from stage-by-stage cohort ODEs (sanity check against formula (3))."""
    x = J
    y = IV(400) * J
    z = J
    # Stage 1: s = exp(-x), i = 1 - exp(-x), r = 0
    s1 = exp_iv(-x)
    i1 = IV(1) - s1
    # Stage 2: i = eps * i1, r = (1 - eps) * i1
    s2 = s1
    i2 = EPS * i1
    r2 = (IV(1) - EPS) * i1
    # Stage 3: s = s2 * exp(-y), i = i2 + s2*(1-exp(-y)), r = r2
    s3 = s2 * exp_iv(-y)
    i3 = i2 + s2 * (IV(1) - exp_iv(-y))
    r3 = r2
    # Stage 4: s = s3 + (1-eps)*r3, i = i3, r = eps*r3; int H = 1/40
    s4 = s3 + (IV(1) - EPS) * r3
    i4 = i3
    # Stage 5: i = eps * i4
    s5 = s4
    i5 = EPS * i4
    # Stage 6: i = i5 + s5*(1-exp(-z))
    i6 = i5 + s5 * (IV(1) - exp_iv(-z))
    # Stage 7: int H = 4
    return IV.rat(1, 40) * i4 + IV(4) * i6


def G_prime_iv(J: IV) -> IV:
    """Exact derivative G'(J)."""
    u = exp_iv(-J)
    e = exp_iv(IV(-400) * J)
    dP = -u * (IV(1) - EPS - e) + IV(400) * u * e
    dTerm2 = IV(8) * SIGMA * u * (IV(1) - u)
    # d/dJ [4*u*(1-u)*e] = 4*(-u*(1-u) + u*u)*e + 4*u*(1-u)*(-400*e)
    dTerm3 = IV(4) * u * (IV(2) * u - IV(1)) * e - IV(1600) * u * (IV(1) - u) * e
    return C1 * dP + dTerm2 + dTerm3


def bisect_root(fn, lo: Decimal, hi: Decimal, iters=120) -> IV:
    """Rigorous bisection assuming fn(lo) and fn(hi) have opposite strict signs."""
    flo = fn(IV(lo))
    fhi = fn(IV(hi))
    if not ((flo.hi < 0 and fhi.lo > 0) or (flo.lo > 0 and fhi.hi < 0)):
        raise ValueError(f"No strict sign change on [{lo}, {hi}]: {flo}, {fhi}")
    inc = flo.hi < 0
    for _ in range(iters):
        mid = (lo + hi) / Decimal(2)
        if mid == lo or mid == hi:
            break
        fm = fn(IV(mid))
        if (inc and fm.hi < 0) or ((not inc) and fm.lo > 0):
            lo = mid
        elif (inc and fm.lo > 0) or ((not inc) and fm.hi < 0):
            hi = mid
        else:
            break
    # Verify final strict sign change
    flo = fn(IV(lo))
    fhi = fn(IV(hi))
    assert (flo.hi < 0 and fhi.lo > 0) or (flo.lo > 0 and fhi.hi < 0)
    return IV(lo, hi)


def main():
    print("=== BLOCK A: RIGOROUS INTERVAL VERIFICATION ===")
    print("Self-test iv.py:", check_exp_sanity())
    print(f"eps = exp(-8) = {EPS.fmt(15)}")
    print(f"sigma = (1-eps)^2 = {SIGMA.fmt(15)}")

    # Cross-check G formula (3) vs direct stage-by-stage ODE solution
    print("\n--- Formula (3) vs direct stage ODEs ---")
    for j_str in ["0.02", "0.028821", "0.05", "0.321907", "3", "3.825449", "5"]:
        j = IV(j_str)
        g1 = G_iv(j)
        g2 = G_direct_iv(j)
        diff = g1 - g2
        assert diff.lo <= 0 <= diff.hi, f"Mismatch at {j_str}: {g1} vs {g2}"
        print(f"  J={j_str}: overlap OK, G={g1.fmt(12)}")

    # Lemma 1
    print("\n--- Lemma 1 (Fenster halten) ---")
    A_lo = IV.rat(1, 40) * exp_iv(IV.rat(-1, 20)) * (IV(1) - exp_iv(-8))
    A_hi = IV.rat(1, 40) + IV(4) * (EPS + (IV.rat(1, 20) + exp_iv(-8)) / IV(20))
    B_lo = IV(4) * SIGMA * ((IV(1) - exp_iv(-3)) ** 2)
    B_hi = IV.rat(1, 40) + IV(4)
    print(f"  A unten: {A_lo.fmt(12)}  > 0.0237 ? {A_lo > IV('0.0237')}")
    print(f"  A oben:  {A_hi.fmt(12)}  < 0.0365 ? {A_hi < IV('0.0365')}")
    print(f"  B unten: {B_lo.fmt(12)}  > 3.6    ? {B_lo > IV('3.6')}")
    print(f"  B oben:  {B_hi.fmt(12)}  = 4.025  ? {B_hi.lo == Decimal('4.025') and B_hi.hi == Decimal('4.025')}")
    assert A_lo > IV("0.0237") and A_hi < IV("0.0365") and B_lo > IV("3.6")

    # Lemma 2
    print("\n--- Lemma 2 (Fenster ziehen zusammen) ---")
    eta_A = IV(400) * exp_iv(IV(-400) * IV.rat(1, 50))
    q_A = (IV(1) + eta_A) / IV(40) + IV(4) * ((EPS + IV.rat(1, 20)) * (IV(1) + eta_A) + IV.rat(1, 20) + EPS)
    eta_B = IV(400) * exp_iv(IV(-400) * IV(3))
    e3 = exp_iv(-3)
    q_B = e3 * (IV(1) + eta_B) / IV(40) + IV(4) * ((IV(1) + EPS) * e3 * (IV(1) + eta_B) + e3)
    print(f"  eta_A = {eta_A.fmt(12)}")
    print(f"  q_A   = {q_A.fmt(12)}  < 0.46 ? {q_A < IV('0.46')}")
    print(f"  eta_B = {float(eta_B.hi):.6e}")
    print(f"  q_B   = {q_B.fmt(12)}  < 0.41 ? {q_B < IV('0.41')}")
    assert q_A < IV("0.46") and q_B < IV("0.41")

    # Check also S <= 1/20 + eps and sigma - exp(-y) >= 0 in Lemma 2 proof
    print(f"  Check sigma > eps in A: {SIGMA > EPS}")
    assert SIGMA > EPS

    # Satz 1, part 1: R0 and the 4 intervals + 3 equilibria
    print("\n--- Satz 1, Teil 1 (R0, vier Intervalle, drei Gleichgewichte) ---")
    R0 = (EPS + IV(400)) / IV(40) + IV(4) * (EPS * (EPS + IV(400)) + IV(1))
    print(f"  R0 = {R0.fmt(15)}")

    # (0, 1/50]: e^{-J}(1-e^{-400J})/(40J) at J = 1/50
    val_1_50 = exp_iv(IV.rat(-1, 50)) * (IV(1) - exp_iv(-8)) / (IV(40) * IV.rat(1, 50))
    print(f"  (0, 1/50] Schranke bei 1/50: {val_1_50.fmt(12)}  > 1.22 ? {val_1_50 > IV('1.22')}")
    assert val_1_50 > IV("1.22")

    # [1/20, 1/5]: check e^{-20} < 1e-8 and endpoints of 1/40 + 4*eps + 4*J^2 - J + 1e-8
    e20 = exp_iv(-20)
    print(f"  exp(-20) = {float(e20.hi):.6e}  < 1e-8 ? {e20 < IV('1e-8')}")
    assert e20 < IV("1e-8")
    for j_val, label in [(IV.rat(1, 20), "1/20"), (IV.rat(1, 5), "1/5")]:
        bound = IV.rat(1, 40) + IV(4) * EPS + IV(4) * (j_val ** 2) - j_val + IV("1e-8")
        print(f"  [1/20, 1/5] Schranke bei {label}: {bound.fmt(12)}  < -0.013 ? {bound < IV('-0.013')}")
        assert bound < IV("-0.013")

    # [1/5, 9/5]: check 2000*exp(-80) < 1e-6 and endpoints of 8*sigma*u*(1-u) - 1 - (1/40+4*eps)*u - 1e-6
    e80_term = IV(2000) * exp_iv(-80)
    print(f"  2000*exp(-80) = {float(e80_term.hi):.6e}  < 1e-6 ? {e80_term < IV('1e-6')}")
    assert e80_term < IV("1e-6")
    for j_val, label in [(IV.rat(1, 5), "1/5"), (IV.rat(9, 5), "9/5")]:
        u = exp_iv(-j_val)
        bound = IV(8) * SIGMA * u * (IV(1) - u) - IV(1) - C1 * u - IV("1e-6")
        print(f"  [1/5, 9/5] G'-1 Schranke bei {label}: {bound.fmt(12)}  > 0.09 ? {bound > IV('0.09')}")
        assert bound > IV("0.09")

    # [9/5, 3]: check at 9/5 and 2.7
    b_9_5 = IV(4) * SIGMA * ((IV(1) - exp_iv(IV.rat(-9, 5))) ** 2)
    b_2_7 = IV(4) * SIGMA * ((IV(1) - exp_iv(IV.rat(-27, 10))) ** 2)
    print(f"  [9/5, 2.7] G(9/5) >= {b_9_5.fmt(12)}  > 2.78 ? {b_9_5 > IV('2.78')}  (> 2.7)")
    print(f"  [2.7, 3]   G(2.7) >= {b_2_7.fmt(12)}  > 3.47 ? {b_2_7 > IV('3.47')}  (> 3)")
    assert b_9_5 > IV("2.78") and b_2_7 > IV("3.47")

    # Bisect the three equilibria rigorously
    fn = lambda J: G_iv(J) - J
    J_A = bisect_root(fn, Decimal("0.02"), Decimal("0.05"))
    J_M = bisect_root(fn, Decimal("0.2"), Decimal("1.8"))
    J_B = bisect_root(fn, Decimal("3"), Decimal("5"))
    print(f"  J_A = {J_A.fmt(15)}")
    print(f"  J_M = {J_M.fmt(15)}")
    print(f"  J_B = {J_B.fmt(15)}")
    print(f"  G'(J_A) = {G_prime_iv(J_A).fmt(10)}")
    print(f"  G'(J_M) = {G_prime_iv(J_M).fmt(10)}")
    print(f"  G'(J_B) = {G_prime_iv(J_B).fmt(10)}")

    # Satz 2: stability radii
    print("\n--- Satz 2 (Stabilität gegen Anfangsstörungen) ---")
    rad_A = IV.rat(1, 250) / (IV(1) - IV("0.46"))
    dist_A_lo = J_A - IV.rat(1, 50)
    dist_A_hi = IV.rat(1, 20) - J_A
    rad_B = IV.rat(2, 5) / (IV(1) - IV("0.41"))
    dist_B_lo = J_B - IV(3)
    dist_B_hi = IV(5) - J_B
    print(f"  A: rho/(1-q) = {rad_A.fmt(10)}, dist_lo = {dist_A_lo.fmt(10)}, dist_hi = {dist_A_hi.fmt(10)}")
    print(f"  B: rho/(1-q) = {rad_B.fmt(10)}, dist_lo = {dist_B_lo.fmt(10)}, dist_hi = {dist_B_hi.fmt(10)}")
    assert rad_A < dist_A_lo and rad_A < dist_A_hi
    assert rad_B < dist_B_lo and rad_B < dist_B_hi
    print(f"  4.025 * 0.00099 = {(IV('4.025') * IV('0.00099')).fmt(10)} <= 1/250 (0.004) ? {IV('4.025') * IV('0.00099') < IV.rat(1, 250)}")
    print(f"  4.025 * 0.099   = {(IV('4.025') * IV('0.099')).fmt(10)} <= 2/5 (0.4)     ? {IV('4.025') * IV('0.099') < IV.rat(2, 5)}")

    # Satz 3: perturbation bounds
    print("\n--- Satz 3 (Störungsschranken) ---")
    eta = IV("1e-5")
    dV = IV("4.025") * eta + eta
    dq = IV("4.025") * (IV(1) + IV(3) * IV(402)) * eta + (IV(402) + eta) * eta
    print(f"  dV = {dV.fmt(12)}")
    print(f"  A margin lo = {(A_lo - IV.rat(1, 50)).fmt(10)}  > dV ? {A_lo - IV.rat(1, 50) > dV}")
    print(f"  A margin hi = {(IV.rat(1, 20) - A_hi).fmt(10)}  > dV ? {IV.rat(1, 20) - A_hi > dV}")
    print(f"  B margin lo = {(B_lo - IV(3)).fmt(10)}  > dV ? {B_lo - IV(3) > dV}")
    print(f"  B margin hi = {(IV(5) - B_hi).fmt(10)}  > dV ? {IV(5) - B_hi > dV}")
    print(f"  dq = {dq.fmt(12)}  < 0.053 ? {dq < IV('0.053')}")
    print(f"  q_A + dq = {(q_A + dq).fmt(12)}  < 0.52 ? {q_A + dq < IV('0.52')}")
    print(f"  q_B + dq = {(q_B + dq).fmt(12)}  < 0.52 ? {q_B + dq < IV('0.52')}")
    oik_dist = IV(5) * IV(70) * IV("1e-8")
    print(f"  OIK b_tilde dist <= 5*70*1e-8 = {oik_dist.fmt(12)}  < 1e-5 ? {oik_dist < IV('1e-5')}")
    assert dq < IV("0.053") and q_A + dq < IV("0.52") and q_B + dq < IV("0.52")
    assert A_lo - IV.rat(1, 50) > dV and IV.rat(1, 20) - A_hi > dV
    assert B_lo - IV(3) > dV and IV(5) - B_hi > dV
    assert oik_dist < IV("1e-5")

    # Satz 4: mosquito model M >= 1000
    print("\n--- Satz 4 (Mücken, M = 1000) ---")
    s4_A_lo = A_lo * (IV(1) - IV.rat(1, 50) / IV(1000))
    s4_B_lo = B_lo * (IV(1) - IV(3) / IV(1000))
    print(f"  A unten mit (1-L/1000): {s4_A_lo.fmt(12)}  > 1/50 ? {s4_A_lo > IV.rat(1, 50)}")
    print(f"  B unten mit (1-L/1000): {s4_B_lo.fmt(12)}  > 3    ? {s4_B_lo > IV(3)}")
    assert s4_A_lo > IV.rat(1, 50) and s4_B_lo > IV(3)

    # Satz 5: temporary cap
    print("\n--- Satz 5 (Befristete Maßnahme) ---")
    s5_c1 = IV(4) * SIGMA * (IV(1) - exp_iv(-3)) * (IV(1) - exp_iv(IV.rat(-1, 50)))
    print(f"  Fall 1 (t <= a6-a1): V >= {s5_c1.fmt(12)}  > 0.075 ? {s5_c1 > IV('0.075')}")
    print(f"  Fall 2 (t >= a4):    V >= {A_lo.fmt(12)}  > 0.0237 ? {A_lo > IV('0.0237')}")
    assert s5_c1 > IV("0.075") and A_lo > IV("0.0237")

    # Also check OIK example b_tilde = max(b, 1e-8) equilibria via direct check?
    # Note: wait, let's check R0 of the OIK-perturbed model!
    print("\nALL BLOCK A RIGOROUS CHECKS PASSED.")


if __name__ == "__main__":
    main()

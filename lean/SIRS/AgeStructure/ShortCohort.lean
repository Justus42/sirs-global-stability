module

public import SIRS.AgeStructure.Response

@[expose] public section

/-!
# More pressure, less than proportionally more infected, if the infection is short

Two cohorts with the same rates `g`, `w` live under the pressures `l` and `k * l`, `1 < k`. Let `s`, `i` and `s'`, `i'` be
their shares of susceptible and infected people, `N = s - s'` and `Z = k * i - i'`. Then

* `N' = -(k * l + w) * N - w * Z + (k - 1) * (l * s + w * i)`,
* `Z' = k * l * N - g * Z`.

If `(1 + c) * w + (1 + 1 / c) * (k * l) ≤ g` for a number `c > 0`, the system for `U = c * N - Z` and `Z` has nonnegative
couplings, and so `Z > 0` (`Cohort.lt_of_fast`). If `w = 0`, the same holds for `N` and `Z` (`Cohort.lt_of_lifelong`).
-/

open Set MeasureTheory

namespace SIRS.AgeStructure

/-- Two functions that start at `0` and push each other up become positive. -/
theorem pos_of_cooperative {U U' Z Z' : ℝ → ℝ} {T K q₀ m₀ : ℝ} (hK : 0 ≤ K) (hq₀ : 0 < q₀) (hm₀ : 0 < m₀)
    (dU : AEDeriv U U' 0 T) (dZ : AEDeriv Z Z' 0 T) (hU : U 0 = 0) (hZ : Z 0 = 0)
    (h : ∀ᵐ t, t ∈ Ioo 0 T → ∃ p ∈ Icc 0 K, ∃ e ∈ Icc 0 K, ∃ m ∈ Icc m₀ K, ∃ n ∈ Icc (-K) K, ∃ q ≥ q₀,
      U' t = -p * U t + e * Z t + q ∧ Z' t = m * U t + n * Z t) {a : ℝ} (ha : a ∈ Ioc 0 T) :
    0 < U a ∧ 0 < Z a := by
  -- both stay nonnegative
  have nonneg : ∀ a ∈ Icc 0 T, 0 ≤ U a ∧ 0 ≤ Z a := by
    intro a ha
    have H := ((((dU.mono le_rfl ha.1 ha.2).min_sq ha.1).add
      ((dZ.mono le_rfl ha.1 ha.2).min_sq ha.1)).const_mul (-1)).nonneg_of_nonneg ha.1 (K := -(4 * K)) (by
        filter_upwards [h] with t h1 ht
        obtain ⟨p, hp, e, he, m, hm, n, hn, q, hq, e1, e2⟩ := h1 ⟨ht.1, ht.2.trans_le ha.2⟩
        rw [e1, e2]
        have b1 := mul_le_mul_of_nonneg_left (min_mul_le (U t) (Z t)) he.1
        have b2 := mul_le_mul_of_nonneg_left (min_mul_le (Z t) (U t)) (hm₀.le.trans hm.1)
        have s1 := min_mul_self (U t)
        have s2 := min_mul_self (Z t)
        have n1 := sq_nonneg (min (U t) 0)
        have n2 := sq_nonneg (min (Z t) 0)
        have c1 := mul_le_mul_of_nonneg_right he.2 (add_nonneg n1 n2)
        have c2 := mul_le_mul_of_nonneg_right hm.2 (add_nonneg n2 n1)
        have c3 := mul_le_mul_of_nonneg_right hn.2 n2
        have c4 := mul_nonneg hp.1 n1
        have c5 := mul_nonneg (hq₀.le.trans hq) (neg_nonneg.2 (min_le_right (U t) 0))
        have c6 := mul_nonneg hK n1
        have f1 : 2 * min (U t) 0 * (-p * U t + e * Z t + q)
            = -2 * (p * min (U t) 0 ^ 2) + e * (2 * (min (U t) 0 * Z t)) - 2 * (q * -min (U t) 0) := by
          rw [← s1]; ring
        have f2 : 2 * min (Z t) 0 * (m * U t + n * Z t)
            = m * (2 * (min (Z t) 0 * U t)) + 2 * (n * min (Z t) 0 ^ 2) := by rw [← s2]; ring
        rw [f1, f2]
        linarith) (by simp [hU, hZ])
    have key : ∀ x : ℝ, min x 0 ^ 2 ≤ 0 → 0 ≤ x := fun x hx =>
      min_eq_right_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hx (sq_nonneg _)))
    have n1 := sq_nonneg (min (U a) 0)
    have n2 := sq_nonneg (min (Z a) 0)
    exact ⟨key _ (by linarith), key _ (by linarith)⟩
  have hT : 0 < T := ha.1.trans_le ha.2
  have hKT : 0 ≤ K * T := mul_nonneg hK hT.le
  -- `U` grows at least linearly
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, η * (1 + K * T) = q₀ :=
    ⟨q₀ / (1 + K * T), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have lowU : ∀ a ∈ Icc 0 T, η * a ≤ U a := fun a ha => by
    have := ((dU.sub (AEDeriv.id_mul η 0 T)).mono le_rfl ha.1 ha.2).nonneg_of_nonneg ha.1 (K := K) (by
      filter_upwards [h] with t h1 ht
      have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le ha.2⟩
      obtain ⟨p, hp, e, he, m, hm, n, hn, q, hq, e1, -⟩ := h1 ht'
      obtain ⟨u, z⟩ := nonneg t (Ioo_subset_Icc_self ht')
      rw [e1]
      have b1 := mul_le_mul_of_nonneg_right hp.2 u
      have b2 := mul_nonneg he.1 z
      have b3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'.2.le hK) hη.le
      linarith) (by simp [hU])
    linarith
  -- `Z` grows at least quadratically
  obtain ⟨ζ, hζ, hζ'⟩ : ∃ ζ > 0, ζ * (2 + K * T) = m₀ * η :=
    ⟨m₀ * η / (2 + K * T), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have ha' := Ioc_subset_Icc_self ha
  have lowZ := ((dZ.sub ((AEDeriv.id_mul ζ 0 T).mul (AEDeriv.id_mul 1 0 T))).mono le_rfl ha'.1
    ha'.2).nonneg_of_nonneg ha'.1 (K := K) (by
      filter_upwards [h] with t h1 ht
      have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le ha'.2⟩
      obtain ⟨p, hp, e, he, m, hm, n, hn, q, hq, -, e2⟩ := h1 ht'
      obtain ⟨u, z⟩ := nonneg t (Ioo_subset_Icc_self ht')
      rw [e2]
      have b1 := mul_le_mul_of_nonneg_right hm.1 u
      have b2 := mul_le_mul_of_nonneg_left (lowU t (Ioo_subset_Icc_self ht')) hm₀.le
      have b3 := mul_le_mul_of_nonneg_right hn.1 z
      have b4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'.2.le hK) (mul_nonneg hζ.le ht'.1.le)
      have b5 : ζ * (2 + K * T) * t = m₀ * η * t := by rw [hζ']
      linarith) (by simp [hZ])
  have p1 := mul_pos hη ha.1
  have p2 := mul_pos hζ (mul_pos ha.1 ha.1)
  exact ⟨p1.trans_le (lowU a ha'), by linarith⟩

section

variable {C T k ℓ : ℝ} {g w l i r i' r' : ℝ → ℝ}

/-- The infected under the larger pressure are less than proportionally more, if recovery is fast. -/
theorem Cohort.lt_of_fast (hg : Rate C g) (hw : Rate C w) (hl : Rate C l) (hl' : Rate C fun t => k * l t)
    (hk : 1 < k) (hℓ : 0 < ℓ) (low : ∀ t ∈ Ioo 0 T, ℓ ≤ l t) (h : Cohort g w l T i r)
    (h' : Cohort g w (fun t => k * l t) T i' r') {c : ℝ} (hc : 0 < c)
    (fast : ∀ᵐ t, t ∈ Ioo 0 T → (1 + c) * w t + (1 + c⁻¹) * (k * l t) ≤ g t) {a : ℝ} (ha : a ∈ Ioc 0 T) :
    i' a < k * i a := by
  have hC : 0 ≤ C := (hg.nonneg 0).trans (hg.le 0)
  have hci := inv_pos.2 hc
  have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  have dN := (h'.dx.add h'.dy).sub (h.dx.add h.dy)
  have dZ := (h.dx.const_mul k).sub h'.dx
  have := (pos_of_cooperative (K := (2 + c⁻¹) * C) (q₀ := c * ((k - 1) * (ℓ * Real.exp (-(C * T)))))
    (m₀ := c⁻¹ * (k * ℓ)) (by positivity) (mul_pos hc (mul_pos (by linarith) (by positivity)))
    (by have := one_pos.trans hk; positivity) ((dN.const_mul c).sub dZ) dZ
    (by simp [h.x_zero, h.y_zero, h'.x_zero, h'.y_zero]) (by simp [h.x_zero, h'.x_zero]) (by
      filter_upwards [fast] with t h1 ht
      have h1 := h1 ht
      have hgt := hg.le t
      have hw0 := hw.nonneg t
      have hwt := hw.le t
      have hg0 := hg.nonneg t
      have hl0 := hl'.nonneg t
      have hlt := hl'.le t
      have htT := Ioo_subset_Icc_self ht
      obtain ⟨hi, -, hs⟩ := h.shares_nonneg hg hw hl htT
      have hs' : Real.exp (-(C * T)) ≤ 1 - i t - r t := (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left ht.2.le hC))).trans (h.sus_ge hg hw hl htT)
      have b1 : c⁻¹ * (k * l t) ≤ c⁻¹ * C := mul_le_mul_of_nonneg_left hlt hci.le
      have b2 := mul_nonneg hci.le hl0
      have b3 := mul_nonneg hc.le hw0
      have b4 := mul_nonneg hci.le hC
      have b5 : ℓ * Real.exp (-(C * T)) ≤ l t * (1 - i t - r t) :=
        mul_le_mul (low t ht) hs' (Real.exp_pos _).le (hl.nonneg t)
      refine ⟨w t + (1 + c⁻¹) * (k * l t), ⟨by linarith, by linarith⟩,
        g t - (1 + c) * w t - (1 + c⁻¹) * (k * l t), ⟨by linarith, by linarith⟩,
        c⁻¹ * (k * l t), ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (low t ht) (by linarith)) hci.le,
          by linarith⟩,
        c⁻¹ * (k * l t) - g t, ⟨by linarith, by linarith⟩,
        c * ((k - 1) * (l t * (1 - i t - r t) + w t * i t)),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hw0 hi]) (by linarith)) hc.le,
        ?_, ?_⟩
      · field_simp; ring
      · field_simp; ring) ha).2
  linarith

/-- The same without a condition on the recovery, if immunity is never lost. -/
theorem Cohort.lt_of_lifelong (hg : Rate C g) (hw : Rate C w) (hl : Rate C l) (hl' : Rate C fun t => k * l t)
    (hk : 1 < k) (hℓ : 0 < ℓ) (low : ∀ t ∈ Ioo 0 T, ℓ ≤ l t) (h : Cohort g w l T i r)
    (h' : Cohort g w (fun t => k * l t) T i' r') (lifelong : ∀ᵐ t, t ∈ Ioo 0 T → w t = 0) {a : ℝ}
    (ha : a ∈ Ioc 0 T) : i' a < k * i a := by
  have hC : 0 ≤ C := (hg.nonneg 0).trans (hg.le 0)
  have dN := (h'.dx.add h'.dy).sub (h.dx.add h.dy)
  have dZ := (h.dx.const_mul k).sub h'.dx
  have := (pos_of_cooperative (K := C) (q₀ := (k - 1) * (ℓ * Real.exp (-(C * T)))) (m₀ := k * ℓ) hC
    (mul_pos (by linarith) (by positivity)) (by have := one_pos.trans hk; positivity) dN dZ
    (by simp [h.x_zero, h.y_zero, h'.x_zero, h'.y_zero]) (by simp [h.x_zero, h'.x_zero]) (by
      filter_upwards [lifelong] with t h1 ht
      have htT := Ioo_subset_Icc_self ht
      have hs' : Real.exp (-(C * T)) ≤ 1 - i t - r t := (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left ht.2.le hC))).trans (h.sus_ge hg hw hl htT)
      refine ⟨k * l t, ⟨hl'.nonneg t, hl'.le t⟩, 0, ⟨le_rfl, hC⟩,
        k * l t, ⟨mul_le_mul_of_nonneg_left (low t ht) (by linarith), hl'.le t⟩,
        -g t, ⟨by linarith [hg.le t], by linarith [hg.nonneg t]⟩, (k - 1) * (l t * (1 - i t - r t)),
        mul_le_mul_of_nonneg_left (mul_le_mul (low t ht) hs' (Real.exp_pos _).le (hl.nonneg t)) (by linarith),
        ?_, ?_⟩
      · rw [h1 ht]; ring
      · ring) ha).2
  linarith

end

end SIRS.AgeStructure

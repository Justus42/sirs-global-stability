module

public import SIRS.Demography.LyapunovV
public import SIRS.Unordered.Statement

@[expose] public section

/-!
# Inequalities for `h r = r - 1 - log r`, and condition (B)

* `hfun_le_of_ge`, `hfun_le_of_le`: upper bounds for `h`;
* `BoundB.exists_cut`: what condition (B) gives for a single city: an inequality for all ratios `p`, with a
  cut-off function `θ` between `1` for small `p` and `0` for large `p`.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

theorem hfun_le_of_ge {p : ℝ} (hp : 1 ≤ p) : hfun p ≤ (p - 1) ^ 2 / (1 + p) := by
  have h1 := Real.le_log_one_add_of_nonneg (x := p - 1) (by linarith)
  have h2 : (p - 1) ^ 2 / (1 + p) = p - 1 - 2 * (p - 1) / (p - 1 + 2) := by
    have h3 : p - 1 + 2 ≠ 0 := by linarith
    have h4 : 1 + p ≠ 0 := by linarith
    field_simp
    ring
  rw [h2]
  unfold hfun
  rw [show 1 + (p - 1) = p by ring] at h1
  linarith

theorem hfun_le_of_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1) : hfun p ≤ (p - 1) ^ 2 / (2 * p) := by
  have h1 : 0 ≤ Real.log p⁻¹ := Real.log_nonneg ((one_le_inv₀ hp0).2 hp)
  have h2 := Real.self_le_sinh_iff.2 h1
  rw [Real.sinh_log (inv_pos.2 hp0), Real.log_inv, inv_inv] at h2
  have h3 : (p - 1) ^ 2 / (2 * p) = p - 1 + (p⁻¹ - p) / 2 := by field_simp; ring
  rw [h3]
  unfold hfun
  linarith

/-- Condition (B) still holds for a slightly smaller number `E`. -/
theorem BoundB.exists_lt {ε a p F : ℝ} (hε : 0 < ε) (h : BoundB ε a p F) :
    ∃ E, 0 ≤ E ∧ E < ε ∧ BoundB E a p F := by
  have h1 : ∀ᶠ E in 𝓝[<] ε, 0 ≤ E := nhdsWithin_le_nhds (eventually_ge_nhds hε)
  have h2 : ∀ᶠ E in 𝓝[<] ε, E < ε := self_mem_nhdsWithin
  have h3 : ∀ᶠ E in 𝓝[<] ε, BoundB E a p F := by
    refine nhdsWithin_le_nhds ?_
    have c1 : Continuous fun E : ℝ => E * (1 + p) := by fun_prop
    have c2 : Continuous fun E : ℝ => 2 * (E - a + a * p) := by fun_prop
    have c3 : Continuous fun E : ℝ => 2 * E * p := by fun_prop
    rcases le_or_gt 1 p with hp | hp
    · filter_upwards [(c1.tendsto ε).eventually_const_lt (h.1 hp).1,
        (c2.tendsto ε).eventually_const_lt (h.1 hp).2] with E e1 e2
      exact ⟨fun _ => ⟨e1, e2⟩, fun h' => absurd h' hp.not_gt⟩
    · filter_upwards [(c3.tendsto ε).eventually_const_lt (h.2 hp)] with E e1
      exact ⟨fun h' => absurd h' hp.not_ge, fun _ => e1⟩
  obtain ⟨E, h4, h5, h6⟩ := (h1.and (h2.and h3)).exists
  exact ⟨E, h4, h5, h6⟩

/-- **What condition (B) gives.** Here `P = μS / (a x*)`, and `F` is the force of infection at the
equilibrium. -/
theorem BoundB.exists_cut {E a P F : ℝ} (hE : 0 ≤ E) (hEa : E ≤ a) (hP : 0 < P) (hF : 0 < F)
    (h : BoundB E a P F) : ∃ P', 0 < P' ∧ P' < P ∧ ∀ p θ : ℝ, 0 < p → 0 ≤ θ → (p ≤ P' → θ = 1) →
      (P ≤ p → θ = 0) → F * hfun p ≤ (p - 1) ^ 2 * E + θ * ((p - 1) ^ 2 / p) * (a * (P - p)) := by
  -- close to `P` and above, the first term suffices
  obtain ⟨P', h0, h1, hbig⟩ : ∃ P', 0 < P' ∧ P' < P ∧ ∀ p, P' ≤ p →
      (1 ≤ p → F ≤ E * (1 + p)) ∧ (p ≤ 1 → F ≤ 2 * E * p) := by
    have c1 : Continuous fun p : ℝ => E * (1 + p) := by fun_prop
    have c2 : Continuous fun p : ℝ => 2 * E * p := by fun_prop
    have e0 : ∀ᶠ p in 𝓝[<] P, 0 < p := nhdsWithin_le_nhds (eventually_gt_nhds hP)
    have e1 : ∀ᶠ p in 𝓝[<] P, p < P := self_mem_nhdsWithin
    have e2 : ∀ᶠ p in 𝓝[<] P, F ≤ E * (1 + max p 1) ∧ (p ≤ 1 → F ≤ 2 * E * p) := by
      refine nhdsWithin_le_nhds ?_
      rcases lt_trichotomy P 1 with hP1 | rfl | hP1
      · filter_upwards [(c2.tendsto P).eventually_const_lt (h.2 hP1), eventually_lt_nhds hP1]
          with p h3 h4
        refine ⟨?_, fun _ => h3.le⟩
        rw [max_eq_right h4.le]
        linarith [mul_le_mul_of_nonneg_left h4.le hE]
      · have h2 := (h.1 le_rfl).1
        filter_upwards [(c2.tendsto 1).eventually_const_lt (by linarith : F < 2 * E * 1)] with p h3
        refine ⟨?_, fun _ => h3.le⟩
        linarith [mul_le_mul_of_nonneg_left (le_max_right p 1) hE]
      · filter_upwards [(c1.tendsto P).eventually_const_lt (h.1 hP1.le).1, eventually_gt_nhds hP1]
          with p h3 h4
        refine ⟨?_, fun h5 => absurd h4 h5.not_gt⟩
        rw [max_eq_left h4.le]
        exact h3.le
    obtain ⟨p, h3, h4, h5, h6⟩ := (e0.and (e1.and e2)).exists
    refine ⟨p, h3, h4, fun p' hp' => ⟨fun h7 => h5.trans ?_, fun h7 => (h6 (hp'.trans h7)).trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_left (by linarith [max_le hp' h7]) hE
    · exact mul_le_mul_of_nonneg_left hp' (by linarith)
  refine ⟨P', h0, h1, fun p θ hp hθ hθ1 hθ0 => ?_⟩
  rcases le_or_gt P' p with h2 | h2
  · have h3 : 0 ≤ θ * ((p - 1) ^ 2 / p) * (a * (P - p)) := by
      rcases le_or_gt P p with h4 | h4
      · rw [hθ0 h4]; simp
      · have := sub_pos.2 h4
        have := hE.trans hEa
        positivity
    suffices F * hfun p ≤ (p - 1) ^ 2 * E by linarith
    rcases le_total 1 p with h4 | h4
    · refine (mul_le_mul_of_nonneg_left (hfun_le_of_ge h4) hF.le).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left ((hbig p h2).1 h4) (sq_nonneg (p - 1))
      linarith
    · refine (mul_le_mul_of_nonneg_left (hfun_le_of_le hp h4) hF.le).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left ((hbig p h2).2 h4) (sq_nonneg (p - 1))
      linarith
  · -- below `P'` the cut-off is `1`
    rw [hθ1 h2.le, one_mul]
    have hpP : p < P := h2.trans h1
    have h3 : (p - 1) ^ 2 * E + (p - 1) ^ 2 / p * (a * (P - p))
        = (p - 1) ^ 2 * ((E - a) * p + a * P) / p := by field_simp; ring
    rw [h3, le_div_iff₀ hp]
    rcases le_total 1 p with h4 | h4
    · obtain ⟨b1, b2⟩ := h.1 (h4.trans hpP.le)
      have h5 : F * p ≤ (1 + p) * ((E - a) * p + a * P) := by
        -- a concave function of `p` that is positive at both ends of `[1, P]`
        have e1 : (P - 1) * ((1 + p) * ((E - a) * p + a * P) - F * p)
            = (P - p) * (2 * (E - a + a * P) - F) + (p - 1) * (P * (E * (1 + P) - F))
              + (a - E) * ((P - 1) * ((p - 1) * (P - p))) := by ring
        have e2 : 0 ≤ (P - 1) * ((1 + p) * ((E - a) * p + a * P) - F * p) := by
          rw [e1]
          have a1 := mul_nonneg (sub_nonneg.2 hpP.le) (sub_nonneg.2 b2.le)
          have a2 := mul_nonneg (sub_nonneg.2 h4) (mul_nonneg hP.le (sub_nonneg.2 b1.le))
          have a3 := mul_nonneg (sub_nonneg.2 hEa) (mul_nonneg (by linarith : 0 ≤ P - 1)
            (mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hpP.le)))
          linarith
        linarith [nonneg_of_mul_nonneg_right e2 (by linarith)]
      have h6 := mul_le_mul_of_nonneg_left (hfun_le_of_ge h4) (mul_pos hF hp).le
      have h7 : F * p * ((p - 1) ^ 2 / (1 + p)) ≤ (p - 1) ^ 2 * ((E - a) * p + a * P) := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left h5 (sq_nonneg (p - 1))
        linarith
      linarith
    · have h5 : F ≤ 2 * ((E - a) * p + a * P) := by
        have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hEa)
        rcases le_or_gt 1 P with h7 | h7
        · linarith [(h.1 h7).2]
        · have h8 := mul_le_mul_of_nonneg_left hpP.le (sub_nonneg.2 hEa)
          linarith [h.2 h7]
      have h6 := mul_le_mul_of_nonneg_left (hfun_le_of_le hp h4) (mul_pos hF hp).le
      have h7 : F * p * ((p - 1) ^ 2 / (2 * p)) = (p - 1) ^ 2 * (F / 2) := by field_simp
      have := mul_le_mul_of_nonneg_left h5 (sq_nonneg (p - 1))
      linarith

end SIRS.Unified.Unordered

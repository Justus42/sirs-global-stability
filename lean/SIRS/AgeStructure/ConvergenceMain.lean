module

public import SIRS.AgeStructure.Solution
public import SIRS.AgeStructure.UniqueMain

@[expose] public section

/-!
# SIRS with age structure: every solution settles

`convergence` proves `ConvergenceTheorem`. If the pressure of a solution is positive at some time `t ≥ ω`, it
tends to the pressure of the equilibrium by `Flow`, and with it the shares, uniformly in age. Otherwise nobody
is infected or immune from time `2 * ω` on.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

theorem convergence : ConvergenceTheorem := by
  intro P hV hS hL hR
  obtain ⟨r₀, hr₀, S₀, I₀, R₀, E₀⟩ : ∃ r, P.HasR0 r ∧ ∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R := by
    obtain ⟨r, hr, h1, h2⟩ := unique_equilibrium P hV hS hL
    obtain ⟨r', hr', h3⟩ := hR
    obtain ⟨S, I, R, E, -⟩ := h2 (by rwa [← hr'.unique hr])
    exact ⟨r, hr, S, I, R, E⟩
  obtain ⟨C, ℓ, b, h, M⟩ := exists_mix hV hS
  obtain ⟨J₀, i, r, hJ₀, H, e, hE⟩ := M.balance E₀
  have hω := hV.ω_pos
  refine ⟨S₀, I₀, R₀, E₀, fun S I R E => ?_⟩
  by_cases hz : ∀ t ≥ P.ω, ∫ σ in 0..P.ω, h σ * I t σ = 0
  · exact Or.inl (M.diesOut E hz)
  right
  push Not at hz
  obtain ⟨t₀, ht₀, hJt⟩ := hz
  have F := M.flow E
  have hpos := F.persists M.setting ht₀
    (lt_of_le_of_ne (F.J_nonneg t₀ (hω.trans_le ht₀)) (Ne.symm hJt))
  -- `I` and `R` are close to the equilibrium at all ages
  have key : ∀ η > 0, ∃ t₂ > P.ω, ∀ t ≥ t₂, ∀ a ∈ Icc 0 P.ω, |I₀ a - I t a| ≤ η ∧ |R₀ a - R t a| ≤ η := by
    intro η hη
    have hB := hV.B_pos
    obtain ⟨t₂, h2, hc⟩ := F.shares_close M.setting (M.slow hL) hJ₀ H e ht₀ hpos (η / P.B) (by positivity)
    refine ⟨t₂, h2, fun t ht a ha => ?_⟩
    have ht0 : 0 < t := hω.trans (h2.trans_le ht)
    rcases ha.1.eq_or_lt with h1 | h1
    · obtain ⟨n1, n2⟩ := E.newborn t ht0
      rw [← h1, n1, n2, E₀.1.newborn.1, E₀.1.newborn.2]
      simp [hη.le]
    rcases ha.2.lt_or_eq with h3 | h3
    · obtain ⟨c1, c2⟩ := hc t ht a ⟨h1, h3⟩
      have hp := pop_nonneg hV a
      have hs : ∀ {x y : ℝ}, |x - y| ≤ η / P.B → |P.pop a * y - P.pop a * x| ≤ η := fun {x y} hxy => by
        rw [← mul_sub, abs_mul, abs_of_nonneg hp, abs_sub_comm]
        calc P.pop a * |x - y| ≤ P.B * (η / P.B) := mul_le_mul (pop_le hV ha) hxy (abs_nonneg _) hB.le
          _ = η := by field_simp
      rw [(hE a ha).2.1, (hE a ha).2.2, ← M.pop_share I t h3, ← M.pop_share R t h3]
      exact ⟨hs c1, hs c2⟩
    · obtain ⟨n1, n2, n3⟩ := E.nonneg t ht0 a ha
      obtain ⟨m1, m2, m3⟩ := E₀.1.nonneg a ha
      have k1 := E.total t ht0 a ha
      have k2 := E₀.1.total a ha
      have k3 : P.pop a = 0 := by rw [h3, pop_end]
      rw [k3] at k1 k2
      rw [show I₀ a = 0 by linarith, show I t a = 0 by linarith, show R₀ a = 0 by linarith,
        show R t a = 0 by linarith]
      simp [hη.le]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Metric.tendstoUniformlyOn_iff] <;> intro η hη <;>
    obtain ⟨t₂, h2, hc⟩ := key (η / 3) (by linarith) <;>
    filter_upwards [eventually_ge_atTop t₂] with t ht a ha <;>
    obtain ⟨c1, c2⟩ := hc t ht a ha <;> rw [Real.dist_eq]
  · have k1 := E.total t (hω.trans (h2.trans_le ht)) a ha
    have k2 := E₀.1.total a ha
    rw [show S₀ a - S t a = -(I₀ a - I t a) + -(R₀ a - R t a) by linarith]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg, abs_neg]; linarith
  · linarith
  · linarith

end SIRS.AgeStructure

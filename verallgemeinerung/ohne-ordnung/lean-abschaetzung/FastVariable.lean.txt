import Mathlib

/-!
Feasibility probe, not part of the library. The step from the limit model to the model with positive rates
`ε`: the two tools and the exact identities for a city of type M.
-/

open Set

namespace Probe

/-- **Fast variables.** `g' = -a g + b` with `a ≥ α > 0` and `|b| ≤ β`: after a short time `|g| ≤ β / α`.
Applied to a difference of two solutions with `α ~ 1/ε` it gives the factor `ε` of the contraction. -/
theorem fast_bound {g a b : ℝ → ℝ} {α β T : ℝ} (hα : 0 < α)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (-a t * g t + b t) (Ici t) t) (hc : ContinuousOn g (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T, α ≤ a t) (hb : ∀ t ∈ Icc 0 T, |b t| ≤ β) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |g t| ≤ |g 0| * Real.exp (-α * t) + β / α := by
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hb 0 hT)
  -- both signs at once
  have key : ∀ (f c : ℝ → ℝ), (∀ t ∈ Icc 0 T, HasDerivWithinAt f (-a t * f t + c t) (Ici t) t) →
      ContinuousOn f (Icc 0 T) → (∀ t ∈ Icc 0 T, |c t| ≤ β) →
      f t ≤ |f 0| * Real.exp (-α * t) + β / α := fun f c hf hfc hc => by
    -- a strict barrier for every `η > 0`
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hB : ∀ s, HasDerivAt (fun s => |f 0| * Real.exp (-α * s) + β / α + η)
        (|f 0| * (Real.exp (-α * s) * (-α))) s := fun s => by
      have := (((hasDerivAt_id s).const_mul (-α)).exp.const_mul |f 0|).add_const (β / α)
      simpa using this.add_const η
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T) hfc
      (fun s hs => hf s ⟨hs.1, hs.2.le⟩) ?_ hB (fun s hs h => ?_) ht
    · simp only [mul_zero, Real.exp_zero, mul_one]
      have := div_nonneg hβ hα.le
      linarith [le_abs_self (f 0)]
    · have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      have h1 := (abs_le.1 (hc s hs')).2
      have h2 : 0 ≤ |f 0| * Real.exp (-α * s) := by positivity
      have h3 := div_nonneg hβ hα.le
      have h4 : α * f s ≤ a s * f s := mul_le_mul_of_nonneg_right (ha s hs') (by rw [h]; positivity)
      have h5 : α * (β / α) = β := by field_simp
      rw [h] at h4 ⊢
      nlinarith [mul_pos hα hη]
  rw [abs_le]
  constructor
  · have h := key (fun s => -g s) (fun s => -b s)
      (fun s hs => (hg s hs).neg.congr_deriv (by ring)) hc.neg (fun s hs => by rw [abs_neg]; exact hb s hs)
    rw [abs_neg] at h
    linarith
  · exact key g b hg hc hb

/-- City M in the normalised variables `p = x/x*`, `v = y/y*`, `u = z/z*`: `A = r = e = 1/ε`,
`F = 1/(2 m ε²)`, `B = F - 1`. The slow variable `v + 2 m ε p + (1 - 2 m ε²) u` moves at speed `O(1)`;
equation (4) of `SATZ.md`. -/
theorem slow_eq {m ε p v u φ : ℝ} (hm : m ≠ 0) (hε : ε ≠ 0) :
    let F := 1 / (2 * m * ε ^ 2)
    let dp := 1 / ε * (1 - p) - F * (p * φ - 1) + (F - 1) * (u - 1)
    let dv := 1 / ε * (p * φ - v)
    let du := 1 / ε * (v - u)
    dv + 2 * m * ε * dp + (1 - 2 * m * ε ^ 2) * du = 2 * m * ((1 - p) + ε * (1 - v)) := by
  simp only
  field_simp
  ring

/-- The fast variable `y = p φ - q`, where `q = u + 2 m ε² (1 - u) + 2 m ε (1 - p)`, has the rate `F φ + 1/ε`. -/
theorem fast_eq {m ε p u φ : ℝ} (hm : m ≠ 0) (hε : ε ≠ 0) :
    let F := 1 / (2 * m * ε ^ 2)
    let q := u + 2 * m * ε ^ 2 * (1 - u) + 2 * m * ε * (1 - p)
    1 / ε * (1 - p) - F * (p * φ - 1) + (F - 1) * (u - 1) = -F * (p * φ - q) := by
  simp only
  field_simp
  ring

end Probe

#print axioms Probe.fast_bound
#print axioms Probe.slow_eq
#print axioms Probe.fast_eq

module

public import SIRS.PartialProtection.Convergence

@[expose] public section

/-!
# The three main statements

`exactlyOneCourse`, `endemicLevel` and `settling` prove the statements of the same name in `Statement.lean`. The proof of
`endemicLevel` and of the facts about the quadratic equation was written by the session that read the statement (report in
`pruefungen/schutzverlauf-zwei-schritte-lean-aussage/`), the other two by the session that wrote the statement.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtection

/-- Every start has exactly one course, and in it no fraction is negative. -/
theorem exactlyOneCourse : ExactlyOneCourse := by
  intro P hP A hA
  obtain ⟨p, z, F, J, M, R⟩ := exists_regular hP hA
  exact ⟨p, z, F, R.course, fun t ht => ⟨R.p_nonneg t ht, R.z_nonneg t ht, R.x_nonneg t ht, R.F_nonneg t ht⟩,
    fun p' z' F' h' => IsCourse.eqOn hP R.course h'⟩

/-- The quadratic equation for the force of infection in an equilibrium. -/
noncomputable def quad (P : Params) (F : ℝ) : ℝ :=
  P.σ * F ^ 2 + (P.d + P.c * (1 - P.σ) - P.c * P.σ * (P.R0 - 1)) * F - P.c * P.d * (P.R0 - 1)

/-- The equilibria with `F ≠ 0`, of either sign, are exactly the roots of `quad`. -/
theorem equilibrium_iff (P : Params) (hP : P.Valid) (hR : 1 < P.R0) (p z F : ℝ) (hF : F ≠ 0) :
    IsEquilibrium P p z F ↔
      P.d + P.σ * F ≠ 0 ∧ quad P F = 0 ∧ z = F / (P.c * P.R0) ∧ p = F / (P.R0 * (P.d + P.σ * F)) := by
  have hc := hP.c_pos
  have hR0 : P.R0 ≠ 0 := by linarith
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hS : P.R0 * P.susceptibility p z = 1 := mul_right_cancel₀ hF (by linarith)
    have hz : z = F / (P.c * P.R0) := by
      rw [eq_div_iff (by positivity)]
      linear_combination (-P.R0) * h2 + F * hS
    have hdF : P.d + P.σ * F ≠ 0 := by
      intro h0
      have : P.c * z = 0 := by rw [h1]; linear_combination p * h0
      rw [hz] at this
      exact hF (by simpa [hc.ne', hR0] using this)
    have hp : p = F / (P.R0 * (P.d + P.σ * F)) := by
      rw [eq_div_iff (mul_ne_zero hR0 hdF)]
      have : P.c * z * P.R0 = F := by rw [hz]; field_simp
      linear_combination (-P.R0) * h1 + this
    refine ⟨hdF, ?_, hz, hp⟩
    have hz' : P.c * P.R0 * z = F := by rw [hz]; field_simp
    have hp' : p * (P.R0 * (P.d + P.σ * F)) = F := by rw [hp]; exact div_mul_cancel₀ _ (mul_ne_zero hR0 hdF)
    unfold Params.susceptibility at hS
    unfold quad
    linear_combination (-(P.c * (P.d + P.σ * F))) * hS - (P.d + P.σ * F) * hz' - P.c * (1 - P.σ) * hp'
  · rintro ⟨hdF, hq, hz, hp⟩
    have hz' : P.c * P.R0 * z = F := by rw [hz]; exact mul_div_cancel₀ _ (mul_ne_zero hc.ne' hR0)
    have hp' : p * (P.R0 * (P.d + P.σ * F)) = F := by rw [hp]; exact div_mul_cancel₀ _ (mul_ne_zero hR0 hdF)
    have hS : P.R0 * P.susceptibility p z = 1 := by
      refine mul_left_cancel₀ (mul_ne_zero hc.ne' hdF) ?_
      unfold quad at hq
      unfold Params.susceptibility
      linear_combination (-1) * hq - (P.d + P.σ * F) * hz' - P.c * (1 - P.σ) * hp'
    refine ⟨?_, ?_, by linear_combination (-F) * hS⟩
    · refine mul_left_cancel₀ hR0 ?_
      linear_combination hz' - hp'
    · refine mul_left_cancel₀ hR0 ?_
      linear_combination F * hS - hz'

/-- There is always one root of each sign. -/
theorem roots (P : Params) (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ F₁ F₂, F₁ < 0 ∧ 0 < F₂ ∧ ∀ F, quad P F = 0 ↔ F = F₁ ∨ F = F₂ := by
  obtain ⟨hc, hd, hσ, -, -, -, -⟩ := hP
  set b := P.d + P.c * (1 - P.σ) - P.c * P.σ * (P.R0 - 1)
  set q := P.c * P.d * (P.R0 - 1)
  have hq : 0 < q := by have : 0 < P.R0 - 1 := by linarith
                        positivity
  have hD : 0 ≤ b ^ 2 + 4 * P.σ * q := by positivity
  set s := √(b ^ 2 + 4 * P.σ * q)
  have hs : s ^ 2 = b ^ 2 + 4 * P.σ * q := Real.sq_sqrt hD
  have hsb : |b| < s := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith [mul_pos hσ hq])
  obtain ⟨h1, h2⟩ := abs_lt.1 hsb
  refine ⟨(-b - s) / (2 * P.σ), (-b + s) / (2 * P.σ), div_neg_of_neg_of_pos (by linarith) (by linarith),
    div_pos (by linarith) (by linarith), fun F => ?_⟩
  have e : quad P F = P.σ * (F - (-b - s) / (2 * P.σ)) * (F - (-b + s) / (2 * P.σ)) := by
    have : quad P F = P.σ * F ^ 2 + b * F - q := rfl
    rw [this]; field_simp; linear_combination hs
  rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [hσ.ne']

/-- For `1 < R0` there is exactly one equilibrium with infection. -/
theorem endemicLevel : EndemicLevel := by
  intro P hP hR
  obtain ⟨F₁, F, h1, hF, hr⟩ := roots P hP hR
  have hd := hP.d_pos; have hσ := hP.σ_pos; have hc := hP.c_pos; have hσ1 := hP.σ_lt_one
  have hdF : 0 < P.d + P.σ * F := by positivity
  have hR0 : 0 < P.R0 := by linarith
  have hE := (equilibrium_iff P hP hR (F / (P.R0 * (P.d + P.σ * F))) (F / (P.c * P.R0)) F hF.ne').2
    ⟨hdF.ne', (hr F).2 (Or.inr rfl), rfl, rfl⟩
  have hS : P.susceptibility (F / (P.R0 * (P.d + P.σ * F))) (F / (P.c * P.R0)) = 1 / P.R0 := by
    rw [eq_div_iff hR0.ne']
    exact mul_right_cancel₀ hF.ne' (by linarith [hE.F_eq])
  refine ⟨_, _, F, hE, by positivity, by positivity, ?_, hF, hS, ?_⟩
  · have : 1 - F / (P.R0 * (P.d + P.σ * F)) - F / (P.c * P.R0) = P.d / (P.R0 * (P.d + P.σ * F)) := by
      unfold Params.susceptibility at hS
      have e : P.d / (P.R0 * (P.d + P.σ * F)) = 1 / P.R0 - P.σ * (F / (P.R0 * (P.d + P.σ * F))) := by field_simp; ring
      rw [e, ← hS]; ring
    rw [this]; positivity
  · intro p' z' F' h hF'
    obtain ⟨-, hq, hz, hp⟩ := (equilibrium_iff P hP hR p' z' F' hF'.ne').1 h
    have : F' = F := ((hr F').1 hq).resolve_left (by linarith)
    subst this; exact ⟨hp, hz, rfl⟩

/-- For `1 < R0` every course whose start contains infection tends to the equilibrium with infection. -/
theorem settling : Settling := by
  intro P hP hR pE zE FE hE hFE A hA hI p' z' F' h'
  obtain ⟨p, z, F, J, M, R⟩ := exists_regular hP hA
  obtain ⟨ep, ez, eF⟩ := IsCourse.eqOn hP R.course h'
  have L := hE.level hP hR hFE
  have hR0 : 0 < P.R0 := one_pos.trans hR
  have hs := R.state hP hA hI hR hE hFE
  have hx : Tendsto (fun t => 1 - p t - z t) atTop (𝓝 (1 - pE - zE)) := (continuous_fst.tendsto _).comp hs
  have hp : Tendsto p atTop (𝓝 pE) := (continuous_snd.tendsto _).comp hs
  have hz : Tendsto z atTop (𝓝 zE) := by
    have h1 := (hx.const_sub 1).sub hp
    rw [show 1 - (1 - pE - zE) - pE = zE by ring] at h1
    exact h1.congr fun t => by ring
  have hS : Tendsto (fun t => P.susceptibility (p t) (z t)) atTop (𝓝 (1 / P.R0)) := by
    rw [L.ρ_eq]; exact hx.add (hp.const_mul P.σ)
  have hF : Tendsto F atTop (𝓝 FE) := by
    have h1 := R.force hP hA (one_div_pos.2 hR0) hS hz
    rwa [L.z_eq, mul_div_cancel_left₀ _ (one_div_pos.2 hR0).ne'] at h1
  have hev : ∀ᶠ t : ℝ in atTop, t ∈ Ici (0 : ℝ) := eventually_ge_atTop 0
  refine ⟨hp.congr' ?_, hz.congr' ?_, hF.congr' ?_⟩
  · filter_upwards [hev] with t ht using (ep ht).symm
  · filter_upwards [hev] with t ht using (ez ht).symm
  · filter_upwards [hev] with t ht using (eF ht).symm

end SIRS.PartialProtection

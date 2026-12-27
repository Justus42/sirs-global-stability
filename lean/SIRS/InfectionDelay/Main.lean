module

public import SIRS.InfectionDelay.Reduction

@[expose] public section

/-!
# SIRS with a fixed delay and saturated infection: the proofs

`exactlyOneCourse`, `endemicLevel`, `settling`, `bothFail` and `bothFailExample` prove the statements of the same name in
`Statement.lean`. The convergence is that of `InfectionResponse.onePopulation`, applied to the data of `Reduction.lean`.
-/

open Set Filter Topology

namespace SIRS.InfectionDelay

/-- Every start has exactly one course. -/
theorem exactlyOneCourse : ExactlyOneCourse := by
  intro P hP hδ A hA
  have hN := hP.size_pos
  obtain ⟨y, z, F, -, hn, hi, hi', -, H⟩ := exists_course hP hδ hA
  refine ⟨_, _, _, H, fun t ht => ?_, fun S' I' R' H' => H.eqOn hP hi H'⟩
  obtain ⟨h1, h2, h3⟩ := hn t ht
  refine ⟨mul_nonneg hN.le h3, hi t, mul_nonneg hN.le h2, ?_⟩
  rw [hi' t ht]
  change _ = P.size
  ring

/-- The equilibrium with infection in explicit form. -/
theorem endemicLevel : EndemicLevel := by
  intro P hP hR S₁ I₁ R₁
  have hB := hP.B_pos
  have hμ := hP.μ_pos
  have hβ := hP.β_pos
  have hα := hP.α_pos
  have hγ := hP.γ_pos
  have hδ := hP.δ_nonneg
  have hμδ : 0 < P.μ + P.δ := by linarith
  have hD : 0 < 1 + P.α * (P.μ + P.γ) / P.β + P.γ / (P.μ + P.δ) := by positivity
  constructor
  · intro H
    have hI := H.I_pos
    have hq : 0 < 1 + P.α * I₁ := by positivity
    have eS : S₁ = (P.μ + P.γ) / P.β * (1 + P.α * I₁) := by
      have h1 := H.I_eq
      unfold Params.G at h1
      have h2 : (P.β * S₁ - (P.μ + P.γ) * (1 + P.α * I₁)) * I₁ = 0 := by
        have h3 : (P.β * S₁ * (I₁ / (1 + P.α * I₁)) - (P.μ + P.γ) * I₁) * (1 + P.α * I₁) =
          (P.β * S₁ - (P.μ + P.γ) * (1 + P.α * I₁)) * I₁ := by field_simp
        rw [← h3, h1, zero_mul]
      have h4 := (mul_eq_zero.1 h2).resolve_right hI.ne'
      field_simp
      linarith
    have eR : R₁ = P.γ / (P.μ + P.δ) * I₁ := by
      have := H.R_eq
      field_simp
      linarith
    refine ⟨?_, eS, eR⟩
    have hsum : P.B / P.μ = S₁ + I₁ + R₁ := by
      rw [div_eq_iff hμ.ne']
      linear_combination H.S_eq + H.I_eq + H.R_eq
    rw [eq_div_iff hD.ne', hsum, eS, eR]
    ring
  · rintro ⟨eI, eS, eR⟩
    have hnum : 0 < P.B / P.μ - (P.μ + P.γ) / P.β := by
      unfold Params.R0 at hR
      rw [one_lt_div (by positivity)] at hR
      rw [sub_pos, div_lt_div_iff₀ hβ hμ]
      linarith
    have hI : 0 < I₁ := by rw [eI]; positivity
    have hq : 0 < 1 + P.α * I₁ := by positivity
    have h1 : P.β * S₁ * P.G I₁ - (P.μ + P.γ) * I₁ = 0 := by
      rw [eS]; unfold Params.G; field_simp; ring
    have h2 : P.γ * I₁ - (P.μ + P.δ) * R₁ = 0 := by
      rw [eR]; field_simp; ring
    have hsum : P.B = P.μ * (S₁ + I₁ + R₁) := by
      have h3 := (eq_div_iff hD.ne').1 eI
      have h4 : P.B / P.μ = S₁ + I₁ + R₁ := by rw [eS, eR]; linear_combination -h3
      rw [← h4]; field_simp
    refine ⟨by rw [eS]; positivity, hI, by rw [eR]; positivity, ?_, h1, h2⟩
    linear_combination hsum - h1 - h2

/-- For `1 < R0` and `0 < δ` every course with infection in the start tends to the equilibrium with infection. -/
theorem settling : Settling := by
  intro P hP hδ hR S₁ I₁ R₁ hE A hA hAI S I R H
  have hN := hP.size_pos
  have hμ := hP.μ_pos
  have hγ := hP.γ_pos
  have hβ := hP.β_pos
  have hα := hP.α_pos
  have hS₁ := hE.S_pos
  have hI₁ := hE.I_pos
  have hsz : P.B = P.μ * P.size := by unfold Params.size; field_simp
  have hsum : S₁ + I₁ + R₁ = P.size := by
    refine mul_left_cancel₀ hμ.ne' ?_
    rw [← hsz]
    linear_combination -hE.S_eq - hE.I_eq - hE.R_eq
  -- the model with responses
  obtain ⟨y, z, F, C, -, hi, hi', hF, H₀⟩ := exists_course hP hδ hA
  have hR' : 1 < P.β * P.size * P.age.R0 := by
    rw [hP.R0_age]
    refine hR.trans_eq ?_
    unfold Params.R0 Params.size
    field_simp
  obtain ⟨F₁, -, -, huniq, hlim⟩ := InfectionResponse.onePopulation P.age (hP.age hδ) P.response _ hP.response hR'
  -- its equilibrium is the one of the delay system
  have hq : 0 < 1 + P.α * I₁ := by positivity
  have hG : 0 < P.G I₁ := by unfold Params.G; positivity
  have hresp : P.response (I₁ / P.size) = P.β * P.G I₁ := by
    unfold Params.response; rw [mul_div_cancel₀ _ hN.ne']
  have hinf : (P.μ + P.γ) * I₁ = S₁ * (P.β * P.G I₁) := by linear_combination -hE.I_eq
  have hS : 1 + P.age.duration * (P.β * P.G I₁) = P.size / S₁ := by
    rw [eq_div_iff hS₁.ne']
    have h1 : P.age.duration * (S₁ * (P.β * P.G I₁)) = I₁ + R₁ := by
      rw [← hinf]
      have h2 : R₁ = P.γ * I₁ / (P.μ + P.δ) := by
        rw [eq_div_iff (by positivity)]; linear_combination -hE.R_eq
      rw [h2]
      change (P.γ + P.δ + P.μ) / ((P.γ + P.μ) * (P.δ + P.μ)) * _ = _
      field_simp
      ring
    linear_combination h1 + hsum
  have eF : I₁ / P.size = F₁ := by
    refine huniq _ (by positivity) ?_
    rw [hresp, hS, hP.R0_age]
    have h1 : P.β * P.G I₁ = (P.μ + P.γ) * I₁ / S₁ := by
      rw [eq_div_iff hS₁.ne']; linear_combination -hinf
    rw [h1]
    field_simp
  obtain ⟨l1, l2⟩ := hlim (A.age P) (hA.age hP) (hAI.age hP hA) y z F C
  rw [← eF] at l1 l2
  rw [hresp, hS, one_div_div] at l2
  -- the course is the constructed one
  obtain ⟨e1, e2, e3⟩ := H₀.eqOn hP hi H
  have tS : Tendsto S atTop (𝓝 S₁) := by
    have h1 := l2.const_mul P.size
    rw [mul_div_cancel₀ _ hN.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (e1 ht).symm
  have tI : Tendsto I atTop (𝓝 I₁) := by
    have h1 := (l1.comp (tendsto_atTop_add_const_right atTop P.h tendsto_id)).const_mul P.size
    rw [mul_div_cancel₀ _ hN.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 := hP.h_pos
    rw [e2 (show -P.h ≤ t by linarith)]
    simp only [Function.comp, id]
    rw [hF _ (by linarith), add_sub_cancel_right, mul_div_cancel₀ _ hN.ne']
  refine ⟨tS, tI, ?_⟩
  have h1 := (tS.const_sub P.size).sub tI
  rw [show P.size - S₁ - I₁ = R₁ by linear_combination -hsum] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [e1 ht, e2 (show -P.h ≤ t by linarith [hP.h_pos]), e3 ht, hi' t ht]
  ring

/-- The bound in (6.3) is positive, whatever the constants. -/
theorem lossBound_pos {P : Params} (hP : P.Valid) {C₁ C₂ : ℝ} (h1 : 0 < C₁) (h2 : 0 < C₂) : 0 < lossBound P C₁ C₂ := by
  have hB := hP.B_pos
  have hμ := hP.μ_pos
  have hβ := hP.β_pos
  have hγ := hP.γ_pos
  have hG := hP.G_nonneg (div_pos hB hμ).le
  unfold lossBound
  positivity

/-- The case in which both conditions fail. -/
theorem bothFail : BothFail := by
  intro P hP hR S₁ I₁ R₁ hE _ C₁ C₂ hC hslow
  refine settling P hP ?_ hR S₁ I₁ R₁ hE
  have h1 : lossBound P C₁ C₂ ≤ P.δ := by
    by_contra! h
    exact hslow ⟨hP.δ_nonneg, h⟩
  exact (lossBound_pos hP hC.C₁_pos hC.C₂_pos).trans_le h1

/-- The difference quotient of `G`. -/
theorem G_quotient {P : Params} (hP : P.Valid) {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (h : x ≠ w) :
    (P.G x - P.G w) / (x - w) = 1 / ((1 + P.α * x) * (1 + P.α * w)) := by
  have hα := hP.α_pos
  have h1 : x - w ≠ 0 := sub_ne_zero.2 h
  have h2 : 0 < 1 + P.α * x := by positivity
  have h3 : 0 < 1 + P.α * w := by positivity
  unfold Params.G
  field_simp
  ring

/-- The difference quotient of `x / G x` is `α`. -/
theorem div_G_quotient {P : Params} (hP : P.Valid) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) (h : x ≠ w) :
    (x / P.G x - w / P.G w) / (x - w) = P.α := by
  have hα := hP.α_pos
  have h1 : x - w ≠ 0 := sub_ne_zero.2 h
  have h2 : 0 < 1 + P.α * x := by positivity
  have h3 : 0 < 1 + P.α * w := by positivity
  unfold Params.G
  field_simp
  ring

/-- Both conditions can fail together, whatever constants are used. -/
theorem bothFailExample : BothFailExample := by
  let P : Params := ⟨10, 1 / 50, 1 / 20, 1 / 10, 77 / 1000, 3 / 100, 1 / 10⟩
  have hP : P.Valid := by
    constructor <;> norm_num [P]
  have hR : 1 < P.R0 := by norm_num [P, Params.R0]
  have hE := (endemicLevel P hP hR _ _ _).2 ⟨rfl, rfl, rfl⟩
  set I₁ := (P.B / P.μ - (P.μ + P.γ) / P.β) / (1 + P.α * (P.μ + P.γ) / P.β + P.γ / (P.μ + P.δ)) with hI₁
  have hN : P.B / P.μ = 500 := by norm_num [P]
  have hI : 0 < I₁ := hE.I_pos
  have hI5 : I₁ < 500 := by rw [hI₁]; norm_num [P]
  have hα : P.α = 1 / 10 := rfl
  refine ⟨P, hP, hR, by norm_num [P, FastLoss], ⟨_, I₁, _, hE, ?_, fun C₁ C₂ hC => ?_⟩, ?_⟩
  · refine ⟨1 / ((1 + P.α * 500) * (1 + P.α * I₁)), P.α, by positivity, by rw [hα]; norm_num, fun x hx hx5 hne => ?_,
      fun x hx hx5 hne => (div_G_quotient hP hx hI hne).ge⟩
    rw [hN] at hx5
    rw [G_quotient hP hx hI.le hne, hα]
    have h1 : 0 < 1 + 1 / 10 * I₁ := by positivity
    refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ h1.le)
    linarith
  · -- `C₁ ≤ 1 / 51` and `C₂ ≤ 1 / 10`
    have h1 : C₁ ≤ 1 / 51 := by
      have h2 := hC.C₁_le 500 (by norm_num) hN.ge hI5.ne'
      rw [G_quotient hP (by norm_num) hI.le hI5.ne', hα] at h2
      refine h2.trans (one_div_le_one_div_of_le (by norm_num) ?_)
      nlinarith
    have h2 : C₂ ≤ 1 / 10 := by
      have h3 := hC.C₂_le 500 (by norm_num) hN.ge hI5.ne'
      rwa [div_G_quotient hP (by norm_num) hI hI5.ne'] at h3
    have h3 : C₁ * C₂ ≤ 1 / 510 := by
      have := mul_le_mul h1 h2 hC.C₂_pos.le (by norm_num)
      linarith
    have h4 : 0 < C₁ * C₂ := mul_pos hC.C₁_pos hC.C₂_pos
    have e : lossBound P C₁ C₂ = 2 * (C₁ * C₂ * (4947 / 2602)) +
        √((2 * (C₁ * C₂ * (4947 / 2602))) ^ 2 + 2 / 25 * (C₁ * C₂ * (4947 / 2602))) := by
      unfold lossBound
      rw [hN]
      norm_num [P, Params.G]
      ring_nf
    rintro ⟨-, h5⟩
    refine absurd h5 (not_lt.2 ?_)
    rw [e]
    set K := C₁ * C₂ * (4947 / 2602) with hK
    have hK1 : K ≤ 9 / 2000 := by rw [hK]; linarith
    have hK0 : 0 < K := by positivity
    change _ ≤ (3 / 100 : ℝ)
    have h6 : √((2 * K) ^ 2 + 2 / 25 * K) ≤ 3 / 100 - 2 * K := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      nlinarith
    linarith
  · refine ⟨⟨300, fun _ => 150, 50⟩, ⟨by norm_num, continuousOn_const, fun _ _ => by norm_num, by norm_num, ?_⟩,
      ⟨0, ⟨by norm_num [P], le_rfl⟩, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
    rw [hN]; norm_num

end SIRS.InfectionDelay

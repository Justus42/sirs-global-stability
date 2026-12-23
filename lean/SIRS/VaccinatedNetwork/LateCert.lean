module

public import SIRS.VaccinatedNetwork.Base
public import SIRS.VaccinatedNetwork.Late

@[expose] public section

/-!
# The function of a city whose first stage recovers at most as fast as the second one

`exists_lateCert` turns the inequality of `SIRS/VaccinatedNetwork/Late.lean` into a `Cert`. The function is

  `c i * a* i * G ((a i / a* i) / (y i / y* i)) + c i * M i * S ((z i + μ i / δ i) / M i)`,

`M i = a* i + y* i`, with primitives `G` and `S` from `exists_primitive`. The two additional variables are not
needed for such a city. They follow `t' = p * (1 - t)`, and `(t - 1) ^ 2` is added for each of them.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

omit [Fintype ι] in
theorem Params.Basic.units_late (hP : P.Basic) {i : ι} (hδ : 0 < P.δ i) (hκ : P.κ i ≤ P.γ i) {ξ : ℝ} (h0 : 0 < ξ)
    (h1 : ξ < 1) : (P.units i ξ).Late := by
  have hg := hP.γμ_pos i
  have hr := hP.r_pos i
  have hm := hP.m_pos i
  have hΓ := hP.Γ_pos i
  have hα := hP.α_pos i
  have hμ := hP.μ_nonneg i
  refine ⟨div_pos hδ hΓ, div_nonneg (add_nonneg (hP.ν_nonneg i) hμ) hΓ.le,
    div_nonneg (add_nonneg (hP.κ_nonneg i) hμ) hΓ.le, (div_le_one hΓ).2 ?_,
    div_pos hg hm, div_pos hα hm, div_pos (by linarith) h0, ?_, ?_⟩
  · unfold Params.Γ
    rw [le_div_iff₀ hm]
    have := mul_nonneg hα.le (sub_nonneg.2 hκ)
    linarith
  · simp only [Params.units]; field_simp; ring
  · simp only [Params.units, Params.Γ]; field_simp; ring

omit [Fintype ι] in
theorem Params.Basic.units_ratio (hP : P.Basic) (i : ι) :
    (P.unitsAt e i).γ * (P.unitsAt e i).a * (P.α i + P.κ i + P.μ i) = P.γ i + P.μ i := by
  have hg := hP.γμ_pos i
  have hr := hP.r_pos i
  have hm := hP.m_pos i
  simp only [Params.unitsAt, Params.units, Params.Γ]
  field_simp

/-- **One city.** `w` is the derivative of the logarithmic term, `g` the slope of the storage function. -/
theorem late_le (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {s : State ι}
    (hs : s ∈ P.domain) {i : ι} (hδ : 0 < P.δ i) (hε : 0 < (P.unitsAt e i).ε) {w g : ℝ}
    (hw : w = cut (P.unitsAt e i).ε ((P.unitsAt e i).γ * (P.unitsAt e i).a
      * (s.a i / e.a i / (s.y i / e.y i) - 1))) :
    base P c e s i + c i * e.a i * (w * (P.toParams.da s i / e.a i / (s.a i / e.a i)
        - P.toParams.dy s i / e.y i / (s.y i / e.y i))) + c i * (g * P.dz s i)
      ≤ flow P c e s i - c i * (P.Γ i * Params.size e i * (P.unitsAt e i).lateLoss g
        (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i) (P.zt e s i)) := by
  have hd := hP.endemic_mem_domain he
  obtain ⟨X0, A0, Y0, -⟩ := hd i
  obtain ⟨x0, a0, y0, -⟩ := hs i
  obtain ⟨hda, hdy, -⟩ := Params.Basic.field_eq_zero_iff.1 he.2.2 i
  have hflow := Params.flow_units hP he i
  have hdrift := Params.drift_units hP he hδ s
  have hdz := Params.dz_units hP he hδ s
  have hθ := hP.units_ratio (e := e) i
  have hα := hP.α_pos i
  have hw1 : w < 1 := by rw [hw]; exact sub_pos.1 (cut_lt_one hε)
  have h1 := base_le_cut hP he hc hs i hw1
  obtain ⟨B, hB⟩ : ∃ B, B = P.Γ i * Params.size e i := ⟨_, rfl⟩
  have hBa : B = (P.α i + P.κ i + P.μ i) * e.a i := hB.trans hflow
  have hBf : B = e.x i * P.toParams.force e i := hBa.trans hda.symm
  rw [← hBf, ← hdrift, ← hB] at h1
  rw [← hdz, ← hB]
  unfold Units.lateLoss reserve
  rw [← hw]
  have ha : s.a i = e.a i * (s.a i / e.a i) := (mul_div_cancel₀ _ A0.ne').symm
  have hy : s.y i = e.y i * (s.y i / e.y i) := (mul_div_cancel₀ _ Y0.ne').symm
  have h2 : P.toParams.da s i = s.x i * P.toParams.force s i - B * (s.a i / e.a i) := by
    simp only [TwoStage.Params.da]; rw [hBa]; linear_combination -(P.α i + P.κ i + P.μ i) * ha
  have h3 : P.toParams.dy s i = P.α i * e.a i * (s.a i / e.a i - s.y i / e.y i) := by
    simp only [TwoStage.Params.dy]
    linear_combination P.α i * ha - (P.γ i + P.μ i) * hy + (s.y i / e.y i) * hdy
  have ε0 : 0 < s.a i / e.a i := div_pos a0 A0
  have v0 : 0 < s.y i / e.y i := div_pos y0 Y0
  generalize (P.unitsAt e i).γ * (P.unitsAt e i).a = θ at *
  generalize (P.unitsAt e i).dz (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i) (P.zt e s i) = Z
  generalize (P.unitsAt e i).drift (s.x i / e.x i) (P.zt e s i) = D at h1 ⊢
  have h4 : e.a i * (P.toParams.da s i / e.a i / (s.a i / e.a i)
        - P.toParams.dy s i / e.y i / (s.y i / e.y i))
      = s.x i * P.toParams.force s i / (s.a i / e.a i) - B
        - B * (θ * (s.a i / e.a i / (s.y i / e.y i) - 1)) := by
    rw [h2, h3]
    generalize s.a i / e.a i = ε at *
    generalize s.y i / e.y i = v at *
    have h5 : P.α i * e.a i / e.y i = θ * (P.α i + P.κ i + P.μ i) := by
      rw [hθ, hdy, mul_div_cancel_right₀ _ Y0.ne']
    have h6 : e.a i * (P.α i * e.a i * (ε - v) / e.y i / v) = B * (θ * (ε / v - 1)) := by
      have : e.a i * (P.α i * e.a i * (ε - v) / e.y i / v)
          = e.a i * (P.α i * e.a i / e.y i) * (ε / v - 1) := by field_simp
      rw [this, h5, hBa]; ring
    rw [mul_sub, h6]
    field_simp
  have σ0 : 0 < s.x i / e.x i := div_pos x0 X0
  have h7 : (s.x i / e.x i - 1) / (s.x i / e.x i) = 1 - 1 / (s.x i / e.x i) := by
    rw [sub_div, div_self σ0.ne']
  rw [h7]
  linear_combination h1 + c i * w * h4

/-- **The function of a city with `κ i ≤ γ i`.** -/
theorem exists_lateCert (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i : ι}
    (hδ : 0 < P.δ i) (hκ : P.κ i ≤ P.γ i) : ∃ ρ : ℝ, 1 < ρ ∧ P.x₀ i < ρ * e.x i ∧
      ∀ K : Clock ι, K.Valid → K.σ i = 0 → K.ρ i = ρ → ∀ ξ > 0, ∃ E D, Cert K P c e ξ i E D := by
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  have hratio := Params.isEndemic_ratio hP he i
  have hU : (P.unitsAt e i).Late := hP.units_late hδ hκ hratio.1 hratio.2
  have hR : (P.unitsAt e i).R = P.x₀ i / e.x i := by
    rw [Params.unitsAt, Params.Valid.units_R i hratio.1, one_div_div]
  obtain ⟨ρ, hρ, g, hg, hg0, hgn, hgp, hloss⟩ := hU.exists_slope
  refine ⟨ρ, hU.one_lt_R.trans hρ, (div_lt_iff₀ X0).1 (hR ▸ hρ), fun K hK hσ hKρ ξ hξ => ?_⟩
  -- the numbers and the primitives
  have hε0 := hU.ε_pos
  have hε1 := hU.ε_lt_one
  have hz0 := hU.zs_pos
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (P.unitsAt e i).γ * (P.unitsAt e i).a := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact mul_pos (by linarith [hU.one_le_γ]) hU.a_pos
  have hS := Params.size_pos hP he i
  have hr := hP.r_pos i
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun r => cut (P.unitsAt e i).ε (θ * (r - 1)) := ⟨_, rfl⟩
  have hwc : Continuous w := by rw [hw]; exact (continuous_cut hε0).comp (by fun_prop)
  obtain ⟨G, hG, hG1, hGp⟩ := exists_primitive (g := fun r => w r / r) one_pos
    (hwc.continuousOn.div continuousOn_id fun r hr => (mem_Ioi.1 hr).ne')
    (fun r hr0 hr1 => div_neg_of_neg_of_pos (by
      rw [hw]; exact cut_neg hε0 hε1 (mul_neg_of_pos_of_neg hθ0 (by linarith))) hr0)
    (fun r hr1 => div_pos (by rw [hw]; exact cut_pos (mul_pos hθ0 (by linarith))) (by linarith))
  obtain ⟨S, hSd, hS1, hSp⟩ := exists_primitive hz0 hg hgn hgp
  have hG0 : ∀ r, 0 < r → 0 ≤ G r := fun r hr => by
    by_cases h : r = 1
    · rw [h, hG1]
    · exact (hGp r hr h).le
  have hS0 : ∀ z, 0 < z → 0 ≤ S z := fun z hz => by
    by_cases h : z = (P.unitsAt e i).zs
    · rw [h, hS1]
    · exact (hSp z hz h).le
  have hGc : ContinuousOn G (Ioi 0) := fun r hr => (hG r hr).continuousAt.continuousWithinAt
  have hSc : ContinuousOn S (Ioi 0) := fun z hz => (hSd z hz).continuousAt.continuousWithinAt
  have hcA : 0 < c i * e.a i := mul_pos (hc i) A0
  have hcS : 0 < c i * Params.size e i := mul_pos (hc i) hS
  have hw0 : 0 < c i * (P.Γ i * Params.size e i) := mul_pos (hc i) (mul_pos (hP.Γ_pos i) hS)
  have hp₁ := hK.p₁_pos i
  have hp₂ := hp₁.trans (hK.p_lt i)
  -- the ratio of the two stages
  obtain ⟨T, hT⟩ : ∃ T : State ι → ℝ, T = fun s => s.a i / e.a i / (s.y i / e.y i) := ⟨_, rfl⟩
  have hT0 : ∀ s ∈ P.domain, 0 < T s := fun s hs => by
    rw [hT]; exact div_pos (div_pos (hs i).2.1 A0) (div_pos (hs i).2.2.1 Y0)
  have hz : ∀ s ∈ P.domain, 0 < P.zt e s i := fun s hs => Params.zt_pos hP he hδ hs
  have hdom : ∀ q ∈ K.region P e ξ, q.1 ∈ P.domain := fun q hq => hq.1
  have ca : Continuous fun s : State ι => s.a i / e.a i :=
    (Latency.State.continuous_a i).div_const _
  have cy : Continuous fun s : State ι => s.y i / e.y i :=
    (Latency.State.continuous_y i).div_const _
  have hT' : ContinuousOn T P.domain := by
    rw [hT]
    exact ca.continuousOn.div cy.continuousOn fun s hs => (div_pos (hs i).2.2.1 Y0).ne'
  have cz : ContinuousOn (fun s => P.zt e s i) P.domain := (continuous_zt i).continuousOn
  have c₁ : Continuous fun q : Ext ι => q.2.1 i := by fun_prop
  have c₂ : Continuous fun q : Ext ι => q.2.2 i := by fun_prop
  -- the inequality
  have key : ∀ q ∈ K.region P e ξ, base P c e q.1 i
        + (c i * e.a i * (w (T q.1) * (P.toParams.da q.1 i / e.a i / (q.1.a i / e.a i)
            - P.toParams.dy q.1 i / e.y i / (q.1.y i / e.y i))) + c i * (g (P.zt e q.1 i) * P.dz q.1 i))
      ≤ flow P c e q.1 i ∧ (base P c e q.1 i
        + (c i * e.a i * (w (T q.1) * (P.toParams.da q.1 i / e.a i / (q.1.a i / e.a i)
            - P.toParams.dy q.1 i / e.y i / (q.1.y i / e.y i))) + c i * (g (P.zt e q.1 i) * P.dz q.1 i))
      = flow P c e q.1 i → q.1.x i = e.x i ∧ q.1.a i = e.a i ∧ q.1.z i = e.z i) := fun q hq => by
    obtain ⟨x0, a0, y0, -⟩ := hq.1 i
    have h1 := late_le hP he hc hq.1 hδ hε0 (g := g (P.zt e q.1 i)) (w := w (T q.1)) (by rw [hw, hT, hθ])
    by_cases hr : q.1.x i / e.x i = 1 ∧ q.1.a i / e.a i = 1 ∧ q.1.y i / e.y i = 1 ∧
        P.zt e q.1 i = (P.unitsAt e i).zs
    · refine ⟨?_, fun _ => ⟨(div_eq_one_iff_eq X0.ne').1 hr.1, (div_eq_one_iff_eq A0.ne').1 hr.2.1,
        (Params.zt_eq_iff hP he hδ).1 hr.2.2.2⟩⟩
      have h2 : (P.unitsAt e i).lateLoss (g (P.zt e q.1 i)) (q.1.x i / e.x i) (q.1.a i / e.a i)
          (q.1.y i / e.y i) (P.zt e q.1 i) = 0 := by
        rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hg0]
        simp [Units.lateLoss, hfun, reserve_zero hε0 hε1]
      rw [h2] at h1
      linarith
    · have hsρ : q.1.x i / e.x i ≤ ρ := by
        have := (hq.2 i).2.1
        rw [hKρ] at this
        exact (div_le_iff₀ X0).2 this
      have h2 := hloss _ _ _ _ (div_pos x0 X0) hsρ (div_pos a0 A0) (div_pos y0 Y0) (hz _ hq.1)
        (Params.sum_units hP he hδ q.1) hr
      have h3 := mul_pos hw0 h2
      exact ⟨by linarith, fun h => by linarith⟩
  refine ⟨fun q => c i * e.a i * G (T q.1) + c i * Params.size e i * S (P.zt e q.1 i)
      + ((q.2.1 i - 1) ^ 2 + (q.2.2 i - 1) ^ 2),
    fun q => c i * e.a i * (w (T q.1) * (P.toParams.da q.1 i / e.a i / (q.1.a i / e.a i)
            - P.toParams.dy q.1 i / e.y i / (q.1.y i / e.y i))) + c i * (g (P.zt e q.1 i) * P.dz q.1 i)
      - (2 * K.p₁ i * (q.2.1 i - 1) ^ 2 + 2 * K.p₂ i * (q.2.2 i - 1) ^ 2), ?_⟩
  refine ⟨?_, ?_, fun v hv t ht hvt => ?_, fun q hq => ?_, ?_, fun q hq hx ha h0 => ?_,
    fun q hq => ?_, fun q hq h => ?_⟩
  · -- continuity
    refine ContinuousOn.add ?_ (Continuous.continuousOn (by fun_prop))
    exact ((continuousOn_const.mul (hGc.comp hT' hT0)).add
      (continuousOn_const.mul (hSc.comp cz hz))).comp continuousOn_fst hdom
  · refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
    have hF := P.contDiff_field.continuous
    have hda : Continuous fun s => P.toParams.da s i := (Latency.State.continuous_a i).comp hF
    have hdy : Continuous fun s => P.toParams.dy s i := (Latency.State.continuous_y i).comp hF
    have hdz : Continuous fun s => P.dz s i := (Latency.State.continuous_z i).comp hF
    refine ContinuousOn.comp (t := P.domain) (g := fun s => c i * e.a i * (w (T s)
      * (P.toParams.da s i / e.a i / (s.a i / e.a i) - P.toParams.dy s i / e.y i / (s.y i / e.y i)))
        + c i * (g (P.zt e s i) * P.dz s i)) ?_ continuousOn_fst hdom
    refine (continuousOn_const.mul ((hwc.comp_continuousOn hT').mul (ContinuousOn.sub ?_ ?_))).add
      (continuousOn_const.mul ((hg.comp cz hz).mul hdz.continuousOn))
    · exact (hda.div_const _).continuousOn.div ca.continuousOn fun s hs => (div_pos (hs i).2.1 A0).ne'
    · exact (hdy.div_const _).continuousOn.div cy.continuousOn fun s hs => (div_pos (hs i).2.2.1 Y0).ne'
  · -- the derivative
    obtain ⟨-, a0, y0, -⟩ := hvt.1 i
    have hs := Clock.hasDeriv_state hv ht
    have hin : K.input e (v t).1 i = 1 := by rw [Clock.input, hσ]; ring
    have d₁ := Clock.hasDeriv₁ hv ht i
    have d₂ := Clock.hasDeriv₂ hv ht i
    rw [hin] at d₁ d₂
    have da := (Latency.State.hasDerivWithinAt_a hs i).div_const (e.a i)
    have dy := (Latency.State.hasDerivWithinAt_y hs i).div_const (e.y i)
    have dz := ((Latency.State.hasDerivWithinAt_z hs i).add_const (P.μ i / P.δ i)).div_const
      (Params.size e i)
    have hA := (div_pos a0 A0).ne'
    have hY := (div_pos y0 Y0).ne'
    have dT := da.div dy hY
    have hT1 : T (v t).1 = (v t).1.a i / e.a i / ((v t).1.y i / e.y i) := by rw [hT]
    have e1 := ((hG _ (hT0 _ hvt.1)).comp_hasDerivWithinAt_of_eq t dT hT1).const_mul (c i * e.a i)
    have e2 := ((hSd _ (hz _ hvt.1)).comp_hasDerivWithinAt_of_eq t dz rfl).const_mul
      (c i * Params.size e i)
    have e3 := ((d₁.sub_const 1).pow 2).add ((d₂.sub_const 1).pow 2)
    have e4 := (e1.add e2).add e3
    refine (e4.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) ?_).congr_deriv ?_
    · simp only [hT]; rfl
    · simp only [hT]; rfl
    · change c i * e.a i * (w (T (v t).1) / T (v t).1 * ((P.toParams.da (v t).1 i / e.a i
          * ((v t).1.y i / e.y i) - (v t).1.a i / e.a i * (P.toParams.dy (v t).1 i / e.y i))
            / ((v t).1.y i / e.y i) ^ 2))
        + c i * Params.size e i * (g (P.zt e (v t).1 i) * (P.dz (v t).1 i / Params.size e i)) + _ = _
      rw [hT1]
      generalize w ((v t).1.a i / e.a i / ((v t).1.y i / e.y i)) = W
      generalize g (P.zt e (v t).1 i) = g'
      have f1 : W / ((v t).1.a i / e.a i / ((v t).1.y i / e.y i)) * ((P.toParams.da (v t).1 i / e.a i
          * ((v t).1.y i / e.y i) - (v t).1.a i / e.a i * (P.toParams.dy (v t).1 i / e.y i))
            / ((v t).1.y i / e.y i) ^ 2) = W * (P.toParams.da (v t).1 i / e.a i / ((v t).1.a i / e.a i)
              - P.toParams.dy (v t).1 i / e.y i / ((v t).1.y i / e.y i)) := by
        generalize (v t).1.a i / e.a i = α' at *
        generalize (v t).1.y i / e.y i = β' at *
        field_simp
      have f2 : c i * Params.size e i * (g' * (P.dz (v t).1 i / Params.size e i))
          = c i * (g' * P.dz (v t).1 i) := by field_simp
      rw [f1, f2]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  · have h1 := mul_nonneg hcA.le (hG0 _ (hT0 _ hq.1))
    have h2 := mul_nonneg hcS.le (hS0 _ (hz _ hq.1))
    positivity
  · have h1 : T e = 1 := by rw [hT]; simp [div_self A0.ne', div_self Y0.ne']
    have h2 : P.zt e e i = (P.unitsAt e i).zs := (Params.zs_units hP he hδ).symm
    simp only [Clock.rest, Pi.one_apply]
    rw [h1, h2, hG1, hS1]; ring
  · have h1 := mul_nonneg hcA.le (hG0 _ (hT0 _ hq.1))
    have h2 := mul_nonneg hcS.le (hS0 _ (hz _ hq.1))
    have h3 := sq_nonneg (q.2.1 i - 1)
    have h4 := sq_nonneg (q.2.2 i - 1)
    have h5 : c i * Params.size e i * S (P.zt e q.1 i) = 0 := by linarith
    have h6 : P.zt e q.1 i = (P.unitsAt e i).zs := by
      by_contra h
      exact (mul_pos hcS (hSp _ (hz _ hq.1) h)).ne' h5
    have h7 : (q.2.1 i - 1) ^ 2 = 0 := by linarith
    have h8 : (q.2.2 i - 1) ^ 2 = 0 := by linarith
    exact ⟨hx, ha, (Params.zt_eq_iff hP he hδ).1 h6, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8)⟩
  · have h1 := (key q hq).1
    have h3 : 0 ≤ 2 * K.p₁ i * (q.2.1 i - 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2 * K.p₂ i * (q.2.2 i - 1) ^ 2 := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := key q hq
    have h3 : 0 ≤ 2 * K.p₁ i * (q.2.1 i - 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2 * K.p₂ i * (q.2.2 i - 1) ^ 2 := by positivity
    obtain ⟨g1, g2, g3⟩ := h2 (by linarith)
    have h7 : 2 * K.p₁ i * (q.2.1 i - 1) ^ 2 = 0 := by linarith
    have h8 : 2 * K.p₂ i * (q.2.2 i - 1) ^ 2 = 0 := by linarith
    exact ⟨g1, g2, g3,
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h7).resolve_left (by positivity))),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h8).resolve_left (by positivity)))⟩

end SIRS.VaccinatedNetwork

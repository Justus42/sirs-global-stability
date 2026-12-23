module

public import SIRS.VaccinatedNetwork.Base
public import SIRS.VaccinatedNetwork.Reserve

@[expose] public section

/-!
# The function of a city with lifelong immunity

If `δ i = 0`, no condition is needed: `κ i` and `γ i` may be any rates. The function is

  `c i * a* i * G ((a i / a* i) / (y i / y* i)) + η * ((x i - x* i) + (a i - a* i)) ^ 2`

with a primitive `G` from `exists_primitive` and a small `η`. Without loss of immunity the immune do not act on
the other parts of the city, and `x i + a i` satisfies `(x + a)' = μ - (ν + μ) * x - (α + κ + μ) * a`. The
square adds a negative term in `a i - a* i`, which the logarithmic parts alone do not have. The two additional
variables are treated as in `SIRS/VaccinatedNetwork/LateCert.lean`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- **One city.** `w` is the derivative of the logarithmic term. -/
theorem permanent_le (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {s : State ι}
    (hs : s ∈ P.domain) {i : ι} (hδ : P.δ i = 0) {ε w : ℝ} (hε : 0 < ε)
    (hw : w = cut ε ((P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i)
      * (s.a i / e.a i / (s.y i / e.y i) - 1))) :
    base P c e s i + c i * e.a i * (w * (P.toParams.da s i / e.a i / (s.a i / e.a i)
        - P.toParams.dy s i / e.y i / (s.y i / e.y i)))
      ≤ flow P c e s i - c i * (P.ν i + P.μ i) * ((s.x i - e.x i) ^ 2 / s.x i)
        - c i * (e.x i * P.toParams.force e i) * reserve ε ((P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i)
          * (s.a i / e.a i / (s.y i / e.y i) - 1)) := by
  have hd := hP.endemic_mem_domain he
  obtain ⟨X0, A0, Y0, -⟩ := hd i
  obtain ⟨x0, a0, y0, -⟩ := hs i
  obtain ⟨hda, hdy, -⟩ := Params.Basic.field_eq_zero_iff.1 he.2.2 i
  have hr := hP.r_pos i
  have hw1 : w < 1 := by rw [hw]; exact sub_pos.1 (cut_lt_one hε)
  have h1 := base_le_cut hP he hc hs i hw1
  obtain ⟨B, hB⟩ : ∃ B, B = e.x i * P.toParams.force e i := ⟨_, rfl⟩
  have hBa : B = (P.α i + P.κ i + P.μ i) * e.a i := hB.trans hda
  have hB0 : 0 < B := by rw [hBa]; exact mul_pos hr A0
  have σ0 : 0 < s.x i / e.x i := div_pos x0 X0
  have h0 : 0 ≤ c i * (B * hfun (1 / (s.x i / e.x i))) :=
    mul_nonneg (hc i).le (mul_nonneg hB0.le (hfun_nonneg (one_div_pos.2 σ0)))
  have h8 : (1 - 1 / (s.x i / e.x i)) * ((P.ν i + P.μ i) * (s.x i - e.x i))
      = (P.ν i + P.μ i) * ((s.x i - e.x i) ^ 2 / s.x i) := by
    field_simp
  rw [hδ, zero_mul, sub_zero, ← hB, h8] at h1
  rw [← hB]
  unfold reserve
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
  have hθ : (P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i) * (P.α i + P.κ i + P.μ i)
      = P.γ i + P.μ i := div_mul_cancel₀ _ hr.ne'
  generalize (P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i) = θ at *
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
  linear_combination h1 + h0 + c i * w * h4

/-- The derivative of `x i + a i`. -/
theorem permanent_sum (he : P.IsEndemic e) {i : ι} (hδ : P.δ i = 0) (s : State ι) :
    -(P.toParams.da s i + P.toParams.dy s i + P.dz s i) + P.toParams.da s i
      = -((P.ν i + P.μ i) * (s.x i - e.x i) + (P.α i + P.κ i + P.μ i) * (s.a i - e.a i)) := by
  have h1 := Params.Basic.balance he.2.2 i
  obtain ⟨hda, hdy, -⟩ := Params.Basic.field_eq_zero_iff.1 he.2.2 i
  rw [P.dx_eq, hδ]
  rw [hδ] at h1
  simp only [TwoStage.Params.da]
  linear_combination h1

/-- **The function of a city with `δ i = 0`.** -/
theorem exists_permanentCert (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i : ι}
    (hδ : P.δ i = 0) : ∃ ρ : ℝ, 1 < ρ ∧ P.x₀ i < ρ * e.x i ∧
      ∀ K : Clock ι, K.Valid → K.σ i = 0 → K.ρ i = ρ → ∀ ξ > 0, ∃ E D, Cert K P c e ξ i E D := by
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  have hR : 1 < P.x₀ i / e.x i := (one_lt_div X0).2 (hP.x_lt_x₀ he i)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = P.x₀ i / e.x i + 1 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by linarith
  refine ⟨ρ, by linarith, (div_lt_iff₀ X0).1 (by linarith), fun K hK hσ hKρ ξ hξ => ?_⟩
  -- the numbers and the primitive
  have hr := hP.r_pos i
  have hm : 0 < P.ν i + P.μ i := by linarith [hP.A_pos i]
  obtain ⟨r, hrr⟩ : ∃ r, r = P.α i + P.κ i + P.μ i := ⟨_, rfl⟩
  obtain ⟨m, hmm⟩ : ∃ m, m = P.ν i + P.μ i := ⟨_, rfl⟩
  have hr0 : 0 < r := hrr ▸ hr
  have hm0 : 0 < m := hmm ▸ hm
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos (hP.γμ_pos i) hr
  obtain ⟨η, hη0, hη⟩ : ∃ η, 0 < η ∧ η * ((m + r) ^ 2 * (ρ * e.x i)) = c i * m * r / 2 :=
    ⟨c i * m * r / 2 / ((m + r) ^ 2 * (ρ * e.x i)),
      div_pos (half_pos (mul_pos (mul_pos (hc i) hm0) hr0)) (by positivity),
      div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun r => cut (1 / 2) (θ * (r - 1)) := ⟨_, rfl⟩
  have hwc : Continuous w := by rw [hw]; exact (continuous_cut hε0).comp (by fun_prop)
  obtain ⟨G, hG, hG1, hGp⟩ := exists_primitive (g := fun r => w r / r) one_pos
    (hwc.continuousOn.div continuousOn_id fun r hr => (mem_Ioi.1 hr).ne')
    (fun r hr0 hr1 => div_neg_of_neg_of_pos (by
      rw [hw]; exact cut_neg hε0 hε1 (mul_neg_of_pos_of_neg hθ0 (by linarith))) hr0)
    (fun r hr1 => div_pos (by rw [hw]; exact cut_pos (mul_pos hθ0 (by linarith))) (by linarith))
  have hG0 : ∀ r, 0 < r → 0 ≤ G r := fun r hr => by
    by_cases h : r = 1
    · rw [h, hG1]
    · exact (hGp r hr h).le
  have hGc : ContinuousOn G (Ioi 0) := fun r hr => (hG r hr).continuousAt.continuousWithinAt
  have hcA : 0 < c i * e.a i := mul_pos (hc i) A0
  have hB0 : 0 < c i * (e.x i * P.toParams.force e i) := by
    rw [(Params.Basic.field_eq_zero_iff.1 he.2.2 i).1]; exact mul_pos (hc i) (mul_pos hr A0)
  have hp₁ := hK.p₁_pos i
  have hp₂ := hp₁.trans (hK.p_lt i)
  -- the ratio of the two stages
  obtain ⟨T, hT⟩ : ∃ T : State ι → ℝ, T = fun s => s.a i / e.a i / (s.y i / e.y i) := ⟨_, rfl⟩
  have hT0 : ∀ s ∈ P.domain, 0 < T s := fun s hs => by
    rw [hT]; exact div_pos (div_pos (hs i).2.1 A0) (div_pos (hs i).2.2.1 Y0)
  have hT1z : ∀ s : State ι, s.x i = e.x i → s.a i = e.a i → T s = 1 → s.z i = e.z i :=
    fun s hx ha h => by
      simp only [hT, ha, div_self A0.ne'] at h
      have h1 : s.y i / e.y i = 1 := by
        rw [one_div] at h; exact inv_eq_one.1 h
      have h2 := (div_eq_one_iff_eq Y0.ne').1 h1
      linarith [s.sum_eq_one i, e.sum_eq_one i]
  have hdom : ∀ q ∈ K.region P e ξ, q.1 ∈ P.domain := fun q hq => hq.1
  have ca : Continuous fun s : State ι => s.a i / e.a i :=
    (Latency.State.continuous_a i).div_const _
  have cy : Continuous fun s : State ι => s.y i / e.y i :=
    (Latency.State.continuous_y i).div_const _
  have hT' : ContinuousOn T P.domain := by
    rw [hT]
    exact ca.continuousOn.div cy.continuousOn fun s hs => (div_pos (hs i).2.2.1 Y0).ne'
  have cx := Latency.State.continuous_x (ι := ι) i
  have ca' := Latency.State.continuous_a (ι := ι) i
  have c₁ : Continuous fun q : Ext ι => q.2.1 i := by fun_prop
  have c₂ : Continuous fun q : Ext ι => q.2.2 i := by fun_prop
  -- the inequality
  let D₀ : State ι → ℝ := fun s =>
    c i * e.a i * (w (T s) * (P.toParams.da s i / e.a i / (s.a i / e.a i)
        - P.toParams.dy s i / e.y i / (s.y i / e.y i)))
      + η * (2 * ((s.x i - e.x i) + (s.a i - e.a i))
        * -(m * (s.x i - e.x i) + r * (s.a i - e.a i)))
  have key : ∀ q ∈ K.region P e ξ, base P c e q.1 i + D₀ q.1 ≤ flow P c e q.1 i ∧
      (base P c e q.1 i + D₀ q.1 = flow P c e q.1 i →
        q.1.x i = e.x i ∧ q.1.a i = e.a i ∧ q.1.z i = e.z i) := fun q hq => by
    obtain ⟨x0, a0, y0, -⟩ := hq.1 i
    have h1 := permanent_le hP he hc hq.1 hδ hε0 (w := w (T q.1)) (by rw [hw, hT, hθ])
    rw [← hθ, ← hmm] at h1
    have hxρ : q.1.x i ≤ ρ * e.x i := hKρ ▸ (hq.2 i).2.1
    have hT1 : T q.1 = q.1.a i / e.a i / (q.1.y i / e.y i) := by rw [hT]
    rw [← hT1] at h1
    obtain ⟨V, hV⟩ : ∃ V, V = reserve (1 / 2) (θ * (T q.1 - 1)) := ⟨_, rfl⟩
    rw [← hV] at h1
    have hV0 : 0 ≤ V := hV ▸ reserve_nonneg hε0 hε1
    -- the square
    obtain ⟨u, hu⟩ : ∃ u, u = q.1.x i - e.x i := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = q.1.a i - e.a i := ⟨_, rfl⟩
    have h2 : u ^ 2 / (ρ * e.x i) ≤ u ^ 2 / q.1.x i :=
      div_le_div_of_nonneg_left (sq_nonneg _) x0 hxρ
    have h3 : r * (2 * (u + b) * -(m * u + r * b)) ≤ (m + r) ^ 2 * u ^ 2 - r ^ 2 * b ^ 2 := by
      have k1 := sq_nonneg ((m + r) * u + r * b)
      have k2 : 0 ≤ r * m * u ^ 2 := by positivity
      linarith
    have h4 : η * (2 * (u + b) * -(m * u + r * b))
        ≤ c i * m / 2 * (u ^ 2 / (ρ * e.x i)) - η * r * b ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hr0
      have k1 := mul_le_mul_of_nonneg_left h3 hη0.le
      have k2 : r * (c i * m / 2 * (u ^ 2 / (ρ * e.x i))) = η * ((m + r) ^ 2 * u ^ 2) := by
        have : r * (c i * m / 2 * (u ^ 2 / (ρ * e.x i))) = c i * m * r / 2 * (u ^ 2 / (ρ * e.x i)) := by
          ring
        rw [this, ← hη]; field_simp
      linarith
    have hcm : 0 < c i * m := mul_pos (hc i) hm0
    have h5 := mul_le_mul_of_nonneg_left h2 hcm.le
    have h6 : 0 ≤ c i * m / 2 * (u ^ 2 / (ρ * e.x i)) := by positivity
    have h7 : 0 ≤ η * r * b ^ 2 := by positivity
    have h8 := mul_nonneg hB0.le hV0
    simp only [D₀]
    rw [← hu, ← hb]
    rw [← hu] at h1
    refine ⟨by linarith, fun h => ?_⟩
    have g1 : c i * m / 2 * (u ^ 2 / (ρ * e.x i)) = 0 := by linarith
    have g2 : η * r * b ^ 2 = 0 := by linarith
    have g3 : c i * (e.x i * P.toParams.force e i) * V = 0 := by linarith
    have g4 : q.1.x i = e.x i := by
      have k1 := (mul_eq_zero.1 g1).resolve_left (by positivity)
      have k2 := (div_eq_zero_iff.1 k1).resolve_right (by positivity)
      have k3 := (pow_eq_zero_iff two_ne_zero).1 k2
      linarith
    have g5 : q.1.a i = e.a i := by
      have k1 := (mul_eq_zero.1 g2).resolve_left (by positivity)
      have k3 := (pow_eq_zero_iff two_ne_zero).1 k1
      linarith
    refine ⟨g4, g5, hT1z _ g4 g5 ?_⟩
    by_contra hne
    have k1 := (mul_eq_zero.1 g3).resolve_left hB0.ne'
    exact (hV ▸ reserve_pos hε0 hε1 (mul_ne_zero hθ0.ne' (sub_ne_zero.2 hne))).ne' k1
  refine ⟨fun q => c i * e.a i * G (T q.1) + η * ((q.1.x i - e.x i) + (q.1.a i - e.a i)) ^ 2
      + ((q.2.1 i - 1) ^ 2 + (q.2.2 i - 1) ^ 2),
    fun q => D₀ q.1 - (2 * K.p₁ i * (q.2.1 i - 1) ^ 2 + 2 * K.p₂ i * (q.2.2 i - 1) ^ 2), ?_⟩
  refine ⟨?_, ?_, fun v hv t ht hvt => ?_, fun q hq => ?_, ?_, fun q hq hx ha h0 => ?_,
    fun q hq => ?_, fun q hq h => ?_⟩
  · -- continuity
    refine ContinuousOn.add ?_ (Continuous.continuousOn (by fun_prop))
    exact ((continuousOn_const.mul (hGc.comp hT' hT0)).add (continuous_const.mul
      (((cx.sub continuous_const).add (ca'.sub continuous_const)).pow 2)).continuousOn).comp
      continuousOn_fst hdom
  · refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
    have hF := P.contDiff_field.continuous
    have hda : Continuous fun s => P.toParams.da s i := (Latency.State.continuous_a i).comp hF
    have hdy : Continuous fun s => P.toParams.dy s i := (Latency.State.continuous_y i).comp hF
    refine ContinuousOn.comp (t := P.domain) (g := D₀) ?_ continuousOn_fst hdom
    refine (continuousOn_const.mul ((hwc.comp_continuousOn hT').mul (ContinuousOn.sub ?_ ?_))).add
      (Continuous.continuousOn ?_)
    · exact (hda.div_const _).continuousOn.div ca.continuousOn fun s hs => (div_pos (hs i).2.1 A0).ne'
    · exact (hdy.div_const _).continuousOn.div cy.continuousOn fun s hs => (div_pos (hs i).2.2.1 Y0).ne'
    · have k1 := cx.sub (continuous_const (y := e.x i))
      have k2 := ca'.sub (continuous_const (y := e.a i))
      exact continuous_const.mul ((continuous_const.mul (k1.add k2)).mul
        ((continuous_const.mul k1).add (continuous_const.mul k2)).neg)
  · -- the derivative
    obtain ⟨-, a0, y0, -⟩ := hvt.1 i
    have hs := Clock.hasDeriv_state hv ht
    have hin : K.input e (v t).1 i = 1 := by rw [Clock.input, hσ]; ring
    have d₁ := Clock.hasDeriv₁ hv ht i
    have d₂ := Clock.hasDeriv₂ hv ht i
    rw [hin] at d₁ d₂
    have da' := Latency.State.hasDerivWithinAt_a hs i
    have dx' := Latency.State.hasDerivWithinAt_x hs i
    have da := da'.div_const (e.a i)
    have dy := (Latency.State.hasDerivWithinAt_y hs i).div_const (e.y i)
    have hA := (div_pos a0 A0).ne'
    have hY := (div_pos y0 Y0).ne'
    have dT := da.div dy hY
    have hT1 : T (v t).1 = (v t).1.a i / e.a i / ((v t).1.y i / e.y i) := by rw [hT]
    have e1 := ((hG _ (hT0 _ hvt.1)).comp_hasDerivWithinAt_of_eq t dT hT1).const_mul (c i * e.a i)
    have e2 := (((dx'.sub_const (e.x i)).add (da'.sub_const (e.a i))).pow 2).const_mul η
    have e3 := ((d₁.sub_const 1).pow 2).add ((d₂.sub_const 1).pow 2)
    have e4 := (e1.add e2).add e3
    refine (e4.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) ?_).congr_deriv ?_
    · simp only [hT]; rfl
    · simp only [hT]; rfl
    · have hsum := permanent_sum he hδ (v t).1
      rw [← hmm, ← hrr] at hsum
      change c i * e.a i * (w (T (v t).1) / T (v t).1 * ((P.toParams.da (v t).1 i / e.a i
          * ((v t).1.y i / e.y i) - (v t).1.a i / e.a i * (P.toParams.dy (v t).1 i / e.y i))
            / ((v t).1.y i / e.y i) ^ 2))
        + η * (((2 : ℕ) : ℝ) * (((v t).1.x i - e.x i) + ((v t).1.a i - e.a i)) ^ (2 - 1)
          * (-(P.toParams.da (v t).1 i + P.toParams.dy (v t).1 i + P.dz (v t).1 i)
            + P.toParams.da (v t).1 i)) + _ = _
      rw [hsum]
      simp only [D₀]
      rw [hT1]
      generalize w ((v t).1.a i / e.a i / ((v t).1.y i / e.y i)) = W
      have f1 : W / ((v t).1.a i / e.a i / ((v t).1.y i / e.y i)) * ((P.toParams.da (v t).1 i / e.a i
          * ((v t).1.y i / e.y i) - (v t).1.a i / e.a i * (P.toParams.dy (v t).1 i / e.y i))
            / ((v t).1.y i / e.y i) ^ 2) = W * (P.toParams.da (v t).1 i / e.a i / ((v t).1.a i / e.a i)
              - P.toParams.dy (v t).1 i / e.y i / ((v t).1.y i / e.y i)) := by
        generalize (v t).1.a i / e.a i = α' at *
        generalize (v t).1.y i / e.y i = β' at *
        field_simp
      rw [f1]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  · have h1 := mul_nonneg hcA.le (hG0 _ (hT0 _ hq.1))
    positivity
  · have h1 : T e = 1 := by rw [hT]; simp [div_self A0.ne', div_self Y0.ne']
    simp only [Clock.rest, Pi.one_apply]
    rw [h1, hG1]; ring
  · have h1 := mul_nonneg hcA.le (hG0 _ (hT0 _ hq.1))
    have h2 : 0 ≤ η * ((q.1.x i - e.x i) + (q.1.a i - e.a i)) ^ 2 := by positivity
    have h3 := sq_nonneg (q.2.1 i - 1)
    have h4 := sq_nonneg (q.2.2 i - 1)
    have h5 : c i * e.a i * G (T q.1) = 0 := by linarith
    have h6 : T q.1 = 1 := by
      by_contra h
      exact (mul_pos hcA (hGp _ (hT0 _ hq.1) h)).ne' h5
    have h7 : (q.2.1 i - 1) ^ 2 = 0 := by linarith
    have h8 : (q.2.2 i - 1) ^ 2 = 0 := by linarith
    exact ⟨hx, ha, hT1z _ hx ha h6, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7),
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

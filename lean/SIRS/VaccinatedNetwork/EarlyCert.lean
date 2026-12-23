module

public import SIRS.VaccinatedNetwork.Base
public import SIRS.VaccinatedNetwork.EarlyCity
public import SIRS.VaccinatedNetwork.CoveredStatement

@[expose] public section

/-!
# The function of a city whose first stage recovers faster

`exists_earlyCert` turns the inequality of `SIRS/VaccinatedNetwork/EarlyCity.lean` into a `Cert`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-! ### The city in the units of `SIRS/VaccinatedNetwork/EarlyRates.lean` -/

/-- The rates of city `i`, death rate included. -/
def Params.early (P : Params ι) (i : ι) : Early :=
  ⟨P.α i, P.δ i, P.κ i + P.μ i, P.γ i + P.μ i, P.ν i + P.μ i⟩

omit [Fintype ι] in
theorem Params.Basic.early_valid (hP : P.Basic) {i : ι} (hδ : 0 < P.δ i) (h : P.γ i < P.κ i) : (P.early i).Valid :=
  ⟨hP.α_pos i, hδ, hP.γμ_pos i, by simp only [early]; linarith,
    add_nonneg (hP.ν_nonneg i) (hP.μ_nonneg i)⟩

/-- New infections at the equilibrium. -/
theorem early_flow (hP : P.Basic) (he : P.IsEndemic e) {i : ι} (hδ : 0 < P.δ i) :
    (P.early i).H * (P.x₀ i / e.x i - 1) * e.x i = e.x i * P.toParams.force e i := by
  have hX := (hP.endemic_mem_domain he i).1
  have h1 := Params.Basic.balance he.2.2 i
  have h2 := hP.x₀_eq i
  have h3 := Params.flow_units hP he i
  have hda := (Params.Basic.field_eq_zero_iff.1 he.2.2 i).1
  have hΓ := hP.Γ_pos i
  have h4 : (P.Γ i + P.δ i) * Params.size e i = (P.ν i + P.μ i + P.δ i) * (P.x₀ i - e.x i) := by
    simp only [Params.size] at h3 ⊢
    linear_combination h3 - h1 - h2
  have h5 : (P.early i).Γ = P.Γ i := by
    simp only [Early.Γ, Params.early, Params.Γ]; ring
  have h6 : (P.x₀ i / e.x i - 1) * e.x i = P.x₀ i - e.x i := by field_simp
  have h7 : (P.early i).H = P.Γ i * (P.ν i + P.μ i + P.δ i) / (P.Γ i + P.δ i) := by
    rw [Early.H, h5]; rfl
  rw [mul_assoc, h6, hda, ← h3, h7]
  field_simp
  linear_combination -h4

/-- **The function of a city with `Params.CondA`.** -/
theorem exists_earlyCert (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i : ι}
    (hδ : 0 < P.δ i) (hA : P.CondA i) : ∃ L : Lag, L.Valid ∧ (P.x₀ i < L.ρ * e.x i ∨ P.x₀ i = 1 ∧ 1 ≤ L.ρ * e.x i) ∧
      ∀ K : Clock ι, K.p₁ i = L.p₁ → K.p₂ i = L.p₂ → K.σ i = 1 → K.ρ i = L.ρ → ∀ ξ > 0,
        ∃ E D, Cert K P c e ξ i E D := by
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  have hX1 : e.x i ≤ 1 := by
    have := e.sum_eq_one i
    linarith [(he.1 i).2.1, (he.1 i).2.2.1, (he.1 i).2.2.2]
  have hC := hP.early_valid hδ hA.1
  have hR : 1 < P.x₀ i / e.x i := (one_lt_div X0).2 (hP.x_lt_x₀ he i)
  have hΓ : (P.early i).Γ = P.Γ i := by
    simp only [Early.Γ, Params.early, Params.Γ]; ring
  obtain ⟨L, hL, hρ, hρ', hS⟩ := Early.exists_store hC hR (by
    rw [hΓ]
    change P.δ i * (P.κ i + P.μ i - (P.ν i + P.μ i)) ≤ P.Γ i * (P.ν i + P.μ i + P.δ i) ∨
      P.ν i + P.μ i ≤ P.γ i + P.μ i ∧ P.δ i * (P.κ i + P.μ i - (P.ν i + P.μ i))
        ≤ (P.γ i + P.μ i - (P.ν i + P.μ i)) * (P.α i + (P.κ i + P.μ i) - (P.ν i + P.μ i))
    refine hA.2.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], ?_⟩
    refine le_of_eq_of_le ?_ (h.2.trans (le_of_eq ?_)) <;> ring)
  refine ⟨L, hL, ?_, fun K hp₁ hp₂ hσ hKρ ξ hξ => ?_⟩
  · rcases hρ' with h | h
    · exact Or.inl ((div_lt_iff₀ X0).1 h)
    · have hν : P.ν i + P.μ i = 0 := h
      have hν0 : P.ν i = 0 := by linarith [hP.ν_nonneg i, hP.μ_nonneg i]
      have hx₀ : P.x₀ i = 1 := by
        rw [Params.x₀, hν0, add_zero, div_self]
        linarith [hP.μ_nonneg i]
      refine Or.inr ⟨hx₀, ?_⟩
      rw [← hx₀]
      exact (div_le_iff₀ X0).1 hρ
  obtain ⟨S, hSL, hSv, hineq⟩ := hS ξ hξ
  subst hSL
  obtain ⟨B, hB⟩ : ∃ B, B = e.x i * P.toParams.force e i := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB, (Params.Basic.field_eq_zero_iff.1 he.2.2 i).1]
    exact mul_pos (hP.r_pos i) A0
  have hw : 0 < c i * B := mul_pos (hc i) hB0
  have hok : ∀ q ∈ K.region P e ξ, S.L.Ok (q.2.1 i) (q.2.2 i) := fun q hq => by
    obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := hq.2 i
    rw [hKρ] at h2 h4
    simp only [Clock.mean, hp₁, hp₂] at h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hs : ∀ q ∈ K.region P e ξ, ξ ≤ q.1.x i / e.x i ∧ q.1.x i / e.x i ≤ S.L.ρ := fun q hq => by
    obtain ⟨h1, h2, -⟩ := hq.2 i
    rw [hKρ] at h2
    exact ⟨(le_div_iff₀ X0).2 ((mul_le_of_le_one_right hξ.le hX1).trans h1), (div_le_iff₀ X0).2 h2⟩
  -- continuity of the ingredients
  have cx : Continuous fun q : Ext ι => q.1.x i / e.x i := (Clock.continuous_x i).div_const _
  have cY : Continuous fun q : Ext ι => (q.1.y i - e.y i) / e.x i :=
    (((Latency.State.continuous_y i).comp continuous_fst).sub continuous_const).div_const _
  have cZ : Continuous fun q : Ext ι => (q.1.z i - e.z i) / e.x i :=
    (((Latency.State.continuous_z i).comp continuous_fst).sub continuous_const).div_const _
  have c₁ : Continuous fun q : Ext ι => q.2.1 i := by fun_prop
  have c₂ : Continuous fun q : Ext ι => q.2.2 i := by fun_prop
  have c₃ : Continuous fun q : Ext ι => S.L.t₁₂ (q.2.1 i) (q.2.2 i) := by unfold Lag.t₁₂; fun_prop
  have cE₁ : Continuous fun q : Ext ι => S.errY ((q.1.y i - e.y i) / e.x i) (q.2.1 i) (q.2.2 i) := by
    unfold Early.Store.errY; fun_prop
  have cE₂ : Continuous fun q : Ext ι => S.errZ ((q.1.z i - e.z i) / e.x i) (q.2.1 i) (q.2.2 i) := by
    unfold Early.Store.errZ; fun_prop
  have hρ1 : 0 < S.L.ρ - 1 := sub_pos.2 hL.ρ_gt
  have hh : ∀ {f : Ext ι → ℝ}, Continuous f → (∀ q ∈ K.region P e ξ, 0 < f q) →
      ContinuousOn (fun q => hfun (f q)) (K.region P e ξ) := fun hf h0 =>
    (hf.continuousOn.sub continuousOn_const).sub (hf.continuousOn.log fun q hq => (h0 q hq).ne')
  have hinv : ∀ {f : Ext ι → ℝ}, Continuous f → (∀ q ∈ K.region P e ξ, 0 < f q) →
      ContinuousOn (fun q => 1 / f q) (K.region P e ξ) := fun hf h0 =>
    continuousOn_const.div hf.continuousOn fun q hq => (h0 q hq).ne'
  have n₁ : Continuous fun q : Ext ι => (S.L.ρ - q.2.1 i) / (S.L.ρ - 1) :=
    (continuous_const.sub c₁).div_const _
  have n₂ : Continuous fun q : Ext ι => (S.L.ρ - q.2.2 i) / (S.L.ρ - 1) :=
    (continuous_const.sub c₂).div_const _
  have p₁ : ∀ q ∈ K.region P e ξ, 0 < (S.L.ρ - q.2.1 i) / (S.L.ρ - 1) := fun q hq =>
    div_pos (sub_pos.2 (hok q hq).2.1) hρ1
  have p₂ : ∀ q ∈ K.region P e ξ, 0 < (S.L.ρ - q.2.2 i) / (S.L.ρ - 1) := fun q hq =>
    div_pos (sub_pos.2 (hok q hq).2.2.2.1) hρ1
  -- the inequality in the units of the model
  have key : ∀ q ∈ K.region P e ξ, base P c e q.1 i + c i * B * S.dot (P.early i) (q.1.x i / e.x i)
        ((q.1.y i - e.y i) / e.x i) ((q.1.z i - e.z i) / e.x i) (q.2.1 i) (q.2.2 i)
      ≤ flow P c e q.1 i ∧ (base P c e q.1 i + c i * B * S.dot (P.early i) (q.1.x i / e.x i)
        ((q.1.y i - e.y i) / e.x i) ((q.1.z i - e.z i) / e.x i) (q.2.1 i) (q.2.2 i)
      = flow P c e q.1 i → AtRest e q i) := fun q hq => by
    obtain ⟨h1, h2⟩ := hineq _ ((q.1.y i - e.y i) / e.x i) ((q.1.z i - e.z i) / e.x i) _ _
      (hs q hq).1 (hs q hq).2 (hok q hq)
    have h3 := base_le hP he hc hq.1 i
    have h4 : B * (((P.early i).ν * (q.1.x i / e.x i - 1) - (P.early i).δ
        * ((q.1.z i - e.z i) / e.x i)) / ((P.early i).H * (P.x₀ i / e.x i - 1)))
        = (P.ν i + P.μ i) * (q.1.x i - e.x i) - P.δ i * (q.1.z i - e.z i) := by
      have k1 := early_flow hP he hδ
      rw [← hB] at k1
      have k2 : (P.early i).H * (P.x₀ i / e.x i - 1) ≠ 0 := by
        intro h; rw [h, zero_mul] at k1; exact hB0.ne k1
      rw [← k1]
      generalize (P.early i).H * (P.x₀ i / e.x i - 1) = G at k2 ⊢
      change G * e.x i * (((P.ν i + P.μ i) * (q.1.x i / e.x i - 1) - P.δ i
        * ((q.1.z i - e.z i) / e.x i)) / G) = _
      field_simp
    rw [← hB, ← h4] at h3
    have h5 : c i * (B * hfun (1 / (q.1.x i / e.x i)) + (1 - 1 / (q.1.x i / e.x i))
        * (B * (((P.early i).ν * (q.1.x i / e.x i - 1) - (P.early i).δ
        * ((q.1.z i - e.z i) / e.x i)) / ((P.early i).H * (P.x₀ i / e.x i - 1)))))
        = c i * B * (hfun (1 / (q.1.x i / e.x i)) + (1 - 1 / (q.1.x i / e.x i))
        * (((P.early i).ν * (q.1.x i / e.x i - 1) - (P.early i).δ
        * ((q.1.z i - e.z i) / e.x i)) / ((P.early i).H * (P.x₀ i / e.x i - 1)))) := by ring
    rw [h5] at h3
    have h6 := mul_le_mul_of_nonneg_left h1 hw.le
    refine ⟨by linarith, fun heq => ?_⟩
    -- equality: `x`, `z` and the averages are at rest; then `a` is too
    obtain ⟨g1, g0, g2, g3, g4⟩ := h2 (mul_left_cancel₀ hw.ne' (le_antisymm h6 (by linarith)))
    have f1 : q.1.x i = e.x i := (div_eq_one_iff_eq X0.ne').1 g1
    have f2 : q.1.z i = e.z i := by
      have := (div_eq_zero_iff.1 g2).resolve_right X0.ne'
      linarith
    have f3 : q.1.y i = e.y i := by
      have := (div_eq_zero_iff.1 g0).resolve_right X0.ne'
      linarith
    exact ⟨f1, by linarith [q.1.sum_eq_one i, e.sum_eq_one i], f2, g3, g4⟩
  refine ⟨fun q => c i * B * S.val (P.early i) ((q.1.y i - e.y i) / e.x i) ((q.1.z i - e.z i) / e.x i)
      (q.2.1 i) (q.2.2 i), fun q => c i * B * S.dot (P.early i) (q.1.x i / e.x i)
        ((q.1.y i - e.y i) / e.x i) ((q.1.z i - e.z i) / e.x i) (q.2.1 i) (q.2.2 i), ?_⟩
  refine ⟨?_, ?_, fun v hv t ht hvt => ?_, fun q hq => ?_, ?_, fun q hq hx ha h0 => ?_,
    fun q hq => (key q hq).1, fun q hq => (key q hq).2⟩
  · -- the function is continuous
    refine continuousOn_const.mul (((((((continuousOn_const.mul (hh n₁ p₁)).add
      (continuousOn_const.mul (hh n₂ p₂))).add (continuousOn_const.mul
      (hh c₁ fun q hq => (hok q hq).1))).add (continuousOn_const.mul
      (hh c₂ fun q hq => (hok q hq).2.2.1))).add (continuousOn_const.mul
      (hh c₃ fun q hq => (hok q hq).2.2.2.2))).add ?_).add ?_)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  · -- so is its derivative
    refine continuousOn_const.mul (((((((continuousOn_const.mul (continuousOn_const.mul
        (((hinv n₁ p₁).sub continuousOn_const).mul (cx.sub c₁).continuousOn))).add
      (continuousOn_const.mul (continuousOn_const.mul
        (((hinv n₂ p₂).sub continuousOn_const).mul (cx.sub c₂).continuousOn)))).add
      (continuousOn_const.mul ((continuousOn_const.sub (hinv c₁ fun q hq => (hok q hq).1)).mul
        (cx.sub c₁).continuousOn))).add
      (continuousOn_const.mul ((continuousOn_const.sub (hinv c₂ fun q hq => (hok q hq).2.2.1)).mul
        (cx.sub c₂).continuousOn))).add
      (continuousOn_const.mul ((continuousOn_const.sub (hinv c₃ fun q hq => (hok q hq).2.2.2.2)).mul
        (c₁.sub c₃).continuousOn))).add ?_).add ?_)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  · -- the derivative along solutions
    have hin : K.input e (v t).1 i = (v t).1.x i / e.x i := by rw [Clock.input, hσ]; ring
    have d₁ := Clock.hasDeriv₁ hv ht i
    have d₂ := Clock.hasDeriv₂ hv ht i
    rw [hin, hp₁] at d₁
    rw [hin, hp₂] at d₂
    obtain ⟨-, hdy, hdz⟩ := Params.Basic.field_eq_zero_iff.1 he.2.2 i
    have r1 := (v t).1.sum_eq_one i
    have r2 := e.sum_eq_one i
    have hY := ((Latency.State.hasDerivWithinAt_y (Clock.hasDeriv_state hv ht) i).sub_const
      (e.y i)).div_const (e.x i)
    have hZ := ((Latency.State.hasDerivWithinAt_z (Clock.hasDeriv_state hv ht) i).sub_const
      (e.z i)).div_const (e.x i)
    refine (Early.Store.hasDerivWithinAt_val (C := P.early i) hSv (f := fun τ => (v τ).1.x i / e.x i)
      (hY.congr_deriv ?_) (hZ.congr_deriv ?_) d₁ d₂ (hok _ hvt)).const_mul (c i * B)
    · change (P.α i * (v t).1.a i - (P.γ i + P.μ i) * (v t).1.y i) / e.x i
        = -P.α i * ((v t).1.x i / e.x i - 1 + ((v t).1.z i - e.z i) / e.x i)
          - (P.α i + (P.γ i + P.μ i)) * (((v t).1.y i - e.y i) / e.x i)
      field_simp
      linear_combination P.α i * r1 - P.α i * r2 + hdy
    · change (P.κ i * (v t).1.a i + P.γ i * (v t).1.y i + P.ν i * (v t).1.x i
          - (P.δ i + P.μ i) * (v t).1.z i) / e.x i
        = (P.ν i + P.μ i - (P.κ i + P.μ i)) * ((v t).1.x i / e.x i - 1)
          + (P.γ i + P.μ i - (P.κ i + P.μ i)) * (((v t).1.y i - e.y i) / e.x i)
          - (P.κ i + P.μ i + P.δ i) * (((v t).1.z i - e.z i) / e.x i)
      field_simp
      linear_combination P.κ i * r1 - P.κ i * r2 + hdz
  · exact mul_nonneg hw.le (Early.Store.val_nonneg hC hSv (hok q hq))
  · simp only [Clock.rest, sub_self, zero_div, Pi.one_apply]
    rw [Early.Store.val_self hSv, mul_zero]
  · obtain ⟨g2, g3, g4⟩ := Early.Store.eq_of_val_eq_zero hC hSv (hok q hq)
      ((mul_eq_zero.1 h0).resolve_left hw.ne')
    have := (div_eq_zero_iff.1 g2).resolve_right X0.ne'
    exact ⟨hx, ha, by linarith, g3, g4⟩

end SIRS.VaccinatedNetwork

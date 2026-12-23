module

public import SIRS.VaccinatedNetwork.Certificate
public import SIRS.VaccinatedNetwork.EarlyCity
public import SIRS.VaccinatedNetwork.EarlyStatement

@[expose] public section

/-!
# The function of a city whose first stage recovers faster

`base_le` bounds what the usual function of a city contributes, without a logarithmic term of `a i` and `y i`.
`exists_earlyCert` turns the inequality of `SIRS/VaccinatedNetwork/EarlyCity.lean` into a `Cert`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- **The usual function of one city.** `x* i * force e i` are the new infections at the equilibrium. -/
theorem base_le (hP : P.Valid) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {s : State ι}
    (hs : s ∈ P.domain) (i : ι) : base P c e s i ≤ flow P c e s i
      - c i * (e.x i * P.toParams.force e i * hfun (1 / (s.x i / e.x i)) + (1 - 1 / (s.x i / e.x i))
        * ((P.ν i + P.μ i) * (s.x i - e.x i) - P.δ i * (s.z i - e.z i))) := by
  have hd := hP.endemic_mem_domain he
  obtain ⟨X0, A0, Y0, -⟩ := hd i
  obtain ⟨x0, a0, y0, -⟩ := hs i
  obtain ⟨hda, hdy, -⟩ := Params.Valid.field_eq_zero_iff.1 he.2.2 i
  have hα := hP.α_pos i
  have hq : 0 ≤ TwoStage.secondStage P.toParams c e i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le
      (mul_nonneg (mul_nonneg (hd j).1.le (hP.WI_nonneg j i)) Y0.le)
  have hx' : -(P.toParams.da e i + P.toParams.dy e i + P.dz e i) = 0 := by
    have h1 : P.toParams.da e i = 0 := congrFun (congrArg Prod.fst he.2.2) i
    have h2 : P.toParams.dy e i = 0 := congrFun (congrArg (fun p => p.2.1) he.2.2) i
    have h3 : P.dz e i = 0 := congrFun (congrArg (fun p => p.2.2) he.2.2) i
    rw [h1, h2, h3]; norm_num
  rw [P.dx_eq] at hx'
  obtain ⟨B, hB⟩ : ∃ B, B = e.x i * P.toParams.force e i := ⟨_, rfl⟩
  have hBa : B = (P.α i + P.κ i + P.μ i) * e.a i := hB.trans hda
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s.x i / e.x i := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = s.a i / e.a i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.y i / e.y i := ⟨_, rfl⟩
  have σ0 : 0 < σ := hσ ▸ div_pos x0 X0
  have ε0 : 0 < ε := hε ▸ div_pos a0 A0
  have v0 : 0 < v := hv ▸ div_pos y0 Y0
  have hx : s.x i = e.x i * σ := by rw [hσ, mul_div_cancel₀ _ X0.ne']
  have ha : s.a i = e.a i * ε := by rw [hε, mul_div_cancel₀ _ A0.ne']
  have hy : s.y i = e.y i * v := by rw [hv, mul_div_cancel₀ _ Y0.ne']
  have hxi : e.x i / s.x i = 1 / σ := by rw [hx]; field_simp
  have hai : e.a i / s.a i = 1 / ε := by rw [ha]; field_simp
  have hyi : e.y i / s.y i = 1 / v := by rw [hy]; field_simp
  -- the sum over the infecting cities
  have h1 : e.x i * P.toParams.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
      ≤ ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j))) := by
    have h0 : e.x i * P.toParams.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
        = P.toParams.force s i * (e.x i * (1 - σ / ε))
          + P.toParams.force e i * (e.x i * (1 + Real.log σ - Real.log ε)) := by
      rw [hB]; ring
    rw [h0, TwoStage.Params.force, TwoStage.Params.force, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨-, Aj, Yj, -⟩ := hd j
    obtain ⟨-, aj, yj, -⟩ := hs j
    have k1 := TwoStage.infection_term (m := 1) σ0 (div_pos aj Aj) ε0
    have k2 := TwoStage.infection_term (m := 1) σ0 (div_pos yj Yj) ε0
    have k3 : s.a j = e.a j * (s.a j / e.a j) := (mul_div_cancel₀ _ Aj.ne').symm
    have k4 : s.y j = e.y j * (s.y j / e.y j) := (mul_div_cancel₀ _ Yj.ne').symm
    have k5 := TwoStage.kernel_ge one_pos (div_pos (mul_pos σ0 (div_pos aj Aj)) ε0)
    have k6 := TwoStage.kernel_ge one_pos (div_pos (mul_pos σ0 (div_pos yj Yj)) ε0)
    norm_num at k1 k2 k5 k6
    generalize s.a j / e.a j = ra at k1 k3 k5 ⊢
    generalize s.y j / e.y j = ry at k2 k4 k6 ⊢
    rw [k3, k4]
    have k7 := mul_nonneg (mul_nonneg (mul_nonneg X0.le (hP.WA_nonneg i j)) Aj.le) k5
    have k8 := mul_nonneg (mul_nonneg (mul_nonneg X0.le (hP.WI_nonneg i j)) Yj.le) k6
    linear_combination k7 + k8 - e.x i * P.WA i j * e.a j * k1 - e.x i * P.WI i j * e.y j * k2
  have h4 : (1 - 1 / σ) * (B - s.x i * P.toParams.force s i)
        + (1 - 1 / ε) * (s.x i * P.toParams.force s i - B * ε)
      = e.x i * P.toParams.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
        - B * (ε - Real.log ε) - B * hfun (1 / σ) := by
    rw [hx]
    unfold hfun
    rw [one_div σ, Real.log_inv]
    field_simp
    ring
  -- the second stage
  have h3 : P.toParams.dy s i = P.α i * e.a i * (ε - v) := by
    simp only [TwoStage.Params.dy]; rw [ha, hy]; linear_combination v * hdy
  have h5 : TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
        * ((1 - 1 / v) * P.toParams.dy s i)
      ≤ TwoStage.secondStage P.toParams c e i * ((ε - Real.log ε) - (v - Real.log v)) := by
    have k1 : TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
        * ((1 - 1 / v) * P.toParams.dy s i)
        = TwoStage.secondStage P.toParams c e i * ((1 - 1 / v) * (ε - v)) := by
      rw [h3]; field_simp
    have k2 : (1 - 1 / v) * (ε - v) = (ε - Real.log ε) - (v - Real.log v) - hfun (ε / v) := by
      unfold hfun
      rw [Real.log_div ε0.ne' v0.ne']
      field_simp
      ring
    rw [k1, k2]
    exact mul_le_mul_of_nonneg_left (by linarith [hfun_nonneg (div_pos ε0 v0)]) hq
  have h6 : -(P.toParams.da s i + P.toParams.dy s i + P.dz s i) = B - s.x i * P.toParams.force s i
      - ((P.ν i + P.μ i) * (s.x i - e.x i) - P.δ i * (s.z i - e.z i)) := by
    rw [P.dx_eq, hB]; linear_combination hx'
  have h7 : P.toParams.da s i = s.x i * P.toParams.force s i - B * ε := by
    simp only [TwoStage.Params.da]; rw [hBa, ha]; ring
  unfold base flow
  rw [← hσ, ← hε, ← hv, hxi, hai, hyi, h6, h7, ← hB]
  have h8 := mul_le_mul_of_nonneg_left h1 (hc i).le
  linear_combination h5 + h8 + c i * h4

/-! ### The city in the units of `SIRS/VaccinatedNetwork/EarlyRates.lean` -/

/-- The rates of city `i`, death rate included. -/
def Params.early (P : Params ι) (i : ι) : Early :=
  ⟨P.α i, P.δ i, P.κ i + P.μ i, P.γ i + P.μ i, P.ν i + P.μ i⟩

omit [Fintype ι] in
theorem Params.Valid.early_valid (hP : P.Valid) {i : ι} (h : P.γ i < P.κ i) : (P.early i).Valid :=
  ⟨hP.α_pos i, hP.δ_pos i, hP.γμ_pos i, by simp only [early]; linarith,
    add_nonneg (hP.ν_nonneg i) (hP.μ_nonneg i)⟩

/-- New infections at the equilibrium. -/
theorem early_flow (hP : P.Valid) (he : P.IsEndemic e) (i : ι) :
    (P.early i).H * (P.x₀ i / e.x i - 1) * e.x i = e.x i * P.toParams.force e i := by
  have hX := (hP.endemic_mem_domain he i).1
  have h1 := Params.Valid.balance he.2.2 i
  have h2 := hP.x₀_eq i
  have h3 := Params.flow_units hP he i
  have hda := (Params.Valid.field_eq_zero_iff.1 he.2.2 i).1
  have hΓ := hP.Γ_pos i
  have hδ := hP.δ_pos i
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

/-- **The function of a city with condition (a).** -/
theorem exists_earlyCert (hP : P.Valid) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i : ι}
    (hA : P.CondA i) : ∃ L : Lag, L.Valid ∧ (P.x₀ i < L.ρ * e.x i ∨ P.x₀ i = 1 ∧ 1 ≤ L.ρ * e.x i) ∧
      ∀ K : Clock ι, K.p₁ i = L.p₁ → K.p₂ i = L.p₂ → K.σ i = 1 → K.ρ i = L.ρ → ∀ ξ > 0,
        ∃ E D, Cert K P c e ξ i E D := by
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  have hX1 : e.x i ≤ 1 := by
    have := e.sum_eq_one i
    linarith [(he.1 i).2.1, (he.1 i).2.2.1, (he.1 i).2.2.2]
  have hC := hP.early_valid hA.1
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
        linarith [hP.δ_pos i, hP.μ_nonneg i]
      refine Or.inr ⟨hx₀, ?_⟩
      rw [← hx₀]
      exact (div_le_iff₀ X0).1 hρ
  obtain ⟨S, hSL, hSv, hineq⟩ := hS ξ hξ
  subst hSL
  obtain ⟨B, hB⟩ : ∃ B, B = e.x i * P.toParams.force e i := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB, (Params.Valid.field_eq_zero_iff.1 he.2.2 i).1]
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
      have k1 := early_flow hP he i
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
    obtain ⟨-, hdy, hdz⟩ := Params.Valid.field_eq_zero_iff.1 he.2.2 i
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

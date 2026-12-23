module

public import SIRS.VaccinatedNetwork.Certificate

@[expose] public section

/-!
# What the usual function of a city contributes

`base_le_cut` bounds the derivative of `c i * (G (x i) + G (a i)) + q i / (α i * a* i) * G (y i)` by the terms
that cancel in the sum over all cities, a part that depends on city `i` alone, and a reserve from the
infections that can pay for the derivative of a logarithmic term of `a i` and `y i`.
-/

namespace SIRS.VaccinatedNetwork

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- `h u ≥ w u + log (1 - w)`, the tangents of `h`. -/
theorem tangent_le {w u : ℝ} (hw : w < 1) (hu : 0 < u) :
    w * u + Real.log (1 - w) ≤ u - 1 - Real.log u := by
  have h1 := Real.log_le_sub_one_of_pos (mul_pos (sub_pos.2 hw) hu)
  rw [Real.log_mul (sub_pos.2 hw).ne' hu.ne'] at h1
  linarith

/-- **The usual function of one city.** `x* i * force e i` are the new infections at the equilibrium. The number
`w` may be chosen for every state. It is the derivative of a logarithmic term, see
`SIRS/VaccinatedNetwork/Reserve.lean`. -/
theorem base_le_cut (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {s : State ι}
    (hs : s ∈ P.domain) (i : ι) {w : ℝ} (hw : w < 1) : base P c e s i ≤ flow P c e s i
      - c i * (e.x i * P.toParams.force e i * hfun (1 / (s.x i / e.x i)) + (1 - 1 / (s.x i / e.x i))
        * ((P.ν i + P.μ i) * (s.x i - e.x i) - P.δ i * (s.z i - e.z i)))
      - c i * (w * (s.x i * P.toParams.force s i / (s.a i / e.a i))
        + e.x i * P.toParams.force e i * Real.log (1 - w)) := by
  have hd := hP.endemic_mem_domain he
  obtain ⟨X0, A0, Y0, -⟩ := hd i
  obtain ⟨x0, a0, y0, -⟩ := hs i
  obtain ⟨hda, hdy, -⟩ := Params.Basic.field_eq_zero_iff.1 he.2.2 i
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
        + (w * (s.x i * P.toParams.force s i / ε) + B * Real.log (1 - w))
      ≤ ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j))) := by
    have h0 : e.x i * P.toParams.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
        + (w * (s.x i * P.toParams.force s i / ε) + B * Real.log (1 - w))
        = P.toParams.force s i * (e.x i * ((1 - σ / ε) + w * (σ / ε)))
          + P.toParams.force e i * (e.x i * (1 + Real.log σ - Real.log ε + Real.log (1 - w))) := by
      rw [hB, hx]; ring
    rw [h0, TwoStage.Params.force, TwoStage.Params.force, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨-, Aj, Yj, -⟩ := hd j
    obtain ⟨-, aj, yj, -⟩ := hs j
    -- one kind of contact
    have key : ∀ {ρ : ℝ}, 0 < ρ → ρ * ((1 - σ / ε) + w * (σ / ε))
        + (1 + Real.log σ - Real.log ε + Real.log (1 - w)) ≤ ρ - Real.log ρ := fun {ρ} hρ => by
      have k1 := tangent_le hw (div_pos (mul_pos σ0 hρ) ε0)
      rw [Real.log_div (mul_pos σ0 hρ).ne' ε0.ne', Real.log_mul σ0.ne' hρ.ne'] at k1
      have k2 : σ * ρ / ε = ρ * (σ / ε) := by ring
      rw [k2] at k1
      linarith
    have k1 := key (div_pos aj Aj)
    have k2 := key (div_pos yj Yj)
    have k3 : s.a j = e.a j * (s.a j / e.a j) := (mul_div_cancel₀ _ Aj.ne').symm
    have k4 : s.y j = e.y j * (s.y j / e.y j) := (mul_div_cancel₀ _ Yj.ne').symm
    generalize s.a j / e.a j = ra at k1 k3 ⊢
    generalize s.y j / e.y j = ry at k2 k4 ⊢
    rw [k3, k4]
    have k7 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (mul_nonneg X0.le (hP.WA_nonneg i j)) Aj.le)
    have k8 := mul_le_mul_of_nonneg_left k2 (mul_nonneg (mul_nonneg X0.le (hP.WI_nonneg i j)) Yj.le)
    linear_combination k7 + k8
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

/-- The same without a logarithmic term. -/
theorem base_le (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {s : State ι}
    (hs : s ∈ P.domain) (i : ι) : base P c e s i ≤ flow P c e s i
      - c i * (e.x i * P.toParams.force e i * hfun (1 / (s.x i / e.x i)) + (1 - 1 / (s.x i / e.x i))
        * ((P.ν i + P.μ i) * (s.x i - e.x i) - P.δ i * (s.z i - e.z i))) := by
  have h := base_le_cut hP he hc hs i zero_lt_one
  simpa using h

end SIRS.VaccinatedNetwork

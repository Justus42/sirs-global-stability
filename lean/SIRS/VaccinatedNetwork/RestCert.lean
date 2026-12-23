module

public import SIRS.VaccinatedNetwork.Base
public import SIRS.VaccinatedNetwork.CoveredStatement
public import SIRS.VaccinatedNetwork.Reserve
public import SIRS.VaccinatedNetwork.RestCity

@[expose] public section

/-!
# The function of a city in the remaining case

`exists_restCert` turns the inequality of `SIRS/VaccinatedNetwork/RestCity.lean` into a `Cert`. The function is

  `c i * size i * (A₁ * S₁ (ζ i) + A₂ * S₂ (M i))`

with primitives `S₁`, `S₂` from `exists_primitive`, `ζ i = (z i + μ i / δ i) / (z* i + μ i / δ i)` and
`M i = d - c₀ * (y i / y* i - 1) + c₁ * (ζ i - 1)`. The two additional variables are treated as in
`SIRS/VaccinatedNetwork/LateCert.lean`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

variable {ι : Type*}

/-- `Units.Rest` is all that is left if a city satisfies neither `κ i ≤ γ i` nor `Params.CondA`. -/
theorem Params.Basic.units_rest {P : Params ι} (hP : P.Basic) {i : ι} (hδ : 0 < P.δ i) (hκ : P.γ i < P.κ i)
    (hA : ¬ P.CondA i) {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) : (P.units i ξ).Rest := by
  have hg := hP.γμ_pos i
  have hr := hP.r_pos i
  have hm := hP.m_pos i
  have hΓ := hP.Γ_pos i
  have hα := hP.α_pos i
  have hμ := hP.μ_nonneg i
  have hν := hP.ν_nonneg i
  have hA1 : P.Γ i * (P.ν i + P.μ i + P.δ i) < P.δ i * (P.κ i - P.ν i) := by
    by_contra h
    exact hA ⟨hκ, Or.inl (not_lt.1 h)⟩
  have hνκ : P.ν i < P.κ i := by
    have : 0 < P.δ i * (P.κ i - P.ν i) := lt_of_le_of_lt (by positivity) hA1
    linarith [pos_of_mul_pos_right this hδ.le]
  have hA2 : (P.γ i - P.ν i) * (P.α i + P.κ i - P.ν i) < P.δ i * (P.κ i - P.ν i) := by
    rcases le_or_gt (P.ν i) (P.γ i) with h | h
    · by_contra h2
      exact hA ⟨hκ, Or.inr ⟨h, not_lt.1 h2⟩⟩
    · have h2 : 0 < P.δ i * (P.κ i - P.ν i) := mul_pos hδ (sub_pos.2 hνκ)
      have h3 : (P.γ i - P.ν i) * (P.α i + P.κ i - P.ν i) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
  refine ⟨div_pos hδ hΓ, div_nonneg (add_nonneg hν hμ) hΓ.le, ?_, (one_lt_div hΓ).2 ?_,
    div_pos hg hΓ, div_pos hg hm, div_pos hα hm, div_pos (by linarith) h0, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) hΓ
  · unfold Params.Γ
    rw [div_lt_iff₀ hm]
    have := mul_pos hα (sub_pos.2 hκ)
    linarith
  · simp only [Params.units]; field_simp; ring
  · simp only [Params.units, Params.Γ]; field_simp; ring
  · have e1 : 1 / (P.units i ξ).a = (P.α i + P.κ i + P.μ i) / P.Γ i := by
      simp only [Params.units, Params.Γ]; field_simp
    rw [e1]
    simp only [Params.units]
    have e2 : ((P.γ i + P.μ i) / P.Γ i - (P.ν i + P.μ i) / P.Γ i)
        * ((P.α i + P.κ i + P.μ i) / P.Γ i - (P.ν i + P.μ i) / P.Γ i)
        = (P.γ i - P.ν i) * (P.α i + P.κ i - P.ν i) / (P.Γ i * P.Γ i) := by field_simp; ring
    have e3 : P.δ i / P.Γ i * ((P.κ i + P.μ i) / P.Γ i - (P.ν i + P.μ i) / P.Γ i)
        = P.δ i * (P.κ i - P.ν i) / (P.Γ i * P.Γ i) := by field_simp; ring
    rw [e2, e3]
    exact div_lt_div_of_pos_right hA2 (mul_pos hΓ hΓ)

variable [Fintype ι] {P : Params ι} {e : State ι}

/-- **The function of a city that satisfies neither `κ i ≤ γ i` nor `Params.CondA`.** -/
theorem exists_restCert (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i : ι}
    (hδ : 0 < P.δ i) (hκ : P.γ i < P.κ i) (hA : ¬ P.CondA i) : ∃ ρ : ℝ, 1 < ρ ∧ P.x₀ i < ρ * e.x i ∧
      ∀ K : Clock ι, K.Valid → K.σ i = 0 → K.ρ i = ρ → ∀ ξ > 0, ∃ E D, Cert K P c e ξ i E D := by
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  have hratio := Params.isEndemic_ratio hP he i
  have hU : (P.unitsAt e i).Rest := hP.units_rest hδ hκ hA hratio.1 hratio.2
  have hR : 1 < P.x₀ i / e.x i := (one_lt_div X0).2 (hP.x_lt_x₀ he i)
  refine ⟨P.x₀ i / e.x i + 1, by linarith, (div_lt_iff₀ X0).1 (by linarith),
    fun K hK hσ hKρ ξ hξ => ?_⟩
  -- the numbers and the primitives
  obtain ⟨d, c₀, c₁, A₁, A₂, σ, hd, hc₀, hA₁, hA₂, hσc, hσn, hσp, hstore⟩ := hU.exists_store
  have hz0 := hU.zs_pos
  have hS := Params.size_pos hP he i
  have hΓ := hP.Γ_pos i
  obtain ⟨S₁, hS₁, hS₁1, hS₁p⟩ := exists_primitive one_pos hσc hσn hσp
  have hτc : ContinuousOn (fun M : ℝ => 1 - d / M) (Ioi 0) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id fun r hr => (mem_Ioi.1 hr).ne')
  obtain ⟨S₂, hS₂, hS₂1, hS₂p⟩ := exists_primitive hd hτc
    (fun M h0 h1 => sub_neg.2 ((one_lt_div h0).2 h1))
    (fun M h1 => sub_pos.2 ((div_lt_one (hd.trans h1)).2 h1))
  have hS₁0 : ∀ r, 0 < r → 0 ≤ S₁ r := fun r hr => by
    by_cases h : r = 1
    · rw [h, hS₁1]
    · exact (hS₁p r hr h).le
  have hS₂0 : ∀ r, 0 < r → 0 ≤ S₂ r := fun r hr => by
    by_cases h : r = d
    · rw [h, hS₂1]
    · exact (hS₂p r hr h).le
  have hS₁c : ContinuousOn S₁ (Ioi 0) := fun r hr => (hS₁ r hr).continuousAt.continuousWithinAt
  have hS₂c : ContinuousOn S₂ (Ioi 0) := fun r hr => (hS₂ r hr).continuousAt.continuousWithinAt
  have hcS : 0 < c i * Params.size e i := mul_pos (hc i) hS
  have hp₁ := hK.p₁_pos i
  have hp₂ := hp₁.trans (hK.p_lt i)
  -- the two variables
  obtain ⟨Q, hQ⟩ : ∃ Q : State ι → ℝ, Q = fun s => P.zt e s i / (P.unitsAt e i).zs := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : State ι → ℝ, M = fun s => d - c₀ * (s.y i / e.y i - 1) + c₁ * (Q s - 1) :=
    ⟨_, rfl⟩
  have hzQ : ∀ s, P.zt e s i = (P.unitsAt e i).zs * Q s := fun s => by
    rw [hQ]; exact (mul_div_cancel₀ _ hz0.ne').symm
  have hQ0 : ∀ s ∈ P.domain, 0 < Q s := fun s hs => by
    rw [hQ]; exact div_pos (Params.zt_pos hP he hδ hs) hz0
  have hQ1 : ∀ s, Q s = 1 ↔ s.z i = e.z i := fun s => by
    rw [hQ, ← Params.zt_eq_iff hP he hδ]; exact div_eq_one_iff_eq hz0.ne'
  have hQe : Q e = 1 := (hQ1 e).2 rfl
  have hMe : M e = d := by rw [hM]; simp [hQe, div_self Y0.ne']
  let Q' : State ι → ℝ := fun s => P.dz s i / Params.size e i / (P.unitsAt e i).zs
  let M' : State ι → ℝ := fun s => -(c₀ * (P.toParams.dy s i / e.y i)) + c₁ * Q' s
  let F : State ι → ℝ := fun s => hfun (1 / (s.x i / e.x i)) + (s.x i / e.x i - 1) / (s.x i / e.x i)
        * (P.unitsAt e i).drift (s.x i / e.x i) ((P.unitsAt e i).zs * Q s)
      - A₁ * (σ (Q s) * ((P.unitsAt e i).dz (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i)
        ((P.unitsAt e i).zs * Q s) / (P.unitsAt e i).zs))
      - A₂ * ((1 - d / M s) * (-(c₀ * ((P.unitsAt e i).γ * (s.a i / e.a i - s.y i / e.y i)))
        + c₁ * ((P.unitsAt e i).dz (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i)
        ((P.unitsAt e i).zs * Q s) / (P.unitsAt e i).zs)))
  have hF : ∀ s ∈ P.domain, 0 < M s ∧ 0 ≤ F s ∧
      (F s = 0 → s.x i / e.x i = 1 ∧ Q s = 1 ∧ s.y i / e.y i = 1) := fun s hs => by
    obtain ⟨x0, a0, y0, -⟩ := hs i
    refine hstore _ _ _ _ (div_pos x0 X0) (div_pos a0 A0) (div_pos y0 Y0) (hQ0 s hs) ?_ (M s) (F s)
      (by rw [hM]) rfl
    rw [← hzQ]
    exact Params.sum_units hP he hδ s
  have hdom : ∀ q ∈ K.region P e ξ, q.1 ∈ P.domain := fun q hq => hq.1
  have cQ : Continuous Q := by rw [hQ]; exact (continuous_zt i).div_const _
  have cy : Continuous fun s : State ι => s.y i / e.y i :=
    (Latency.State.continuous_y i).div_const _
  have cM : Continuous M := by
    rw [hM]
    exact (continuous_const.sub (continuous_const.mul (cy.sub continuous_const))).add
      (continuous_const.mul (cQ.sub continuous_const))
  have cQ' : Continuous Q' :=
    (((Latency.State.continuous_z i).comp P.contDiff_field.continuous).div_const _).div_const _
  have cM' : Continuous M' :=
    (continuous_const.mul (((Latency.State.continuous_y i).comp
      P.contDiff_field.continuous).div_const _)).neg.add (continuous_const.mul cQ')
  have hq₁ : Continuous fun q : Ext ι => q.2.1 i := by fun_prop
  have hq₂ : Continuous fun q : Ext ι => q.2.2 i := by fun_prop
  -- the inequality
  let D₀ : State ι → ℝ := fun s => c i * Params.size e i
    * (A₁ * (σ (Q s) * Q' s) + A₂ * ((1 - d / M s) * M' s))
  have hbase : ∀ s ∈ P.domain, base P c e s i + D₀ s
      ≤ flow P c e s i - c i * (P.Γ i * Params.size e i) * F s := fun s hs => by
    obtain ⟨x0, a0, y0, -⟩ := hs i
    obtain ⟨hda, hdy, -⟩ := Params.Basic.field_eq_zero_iff.1 he.2.2 i
    have h1 := base_le hP he hc hs i
    rw [hda, ← Params.flow_units hP he i, ← Params.drift_units hP he hδ s, hzQ] at h1
    have h2 : Q' s = P.Γ i * ((P.unitsAt e i).dz (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i)
        ((P.unitsAt e i).zs * Q s) / (P.unitsAt e i).zs) := by
      simp only [Q']
      rw [← Params.dz_units hP he hδ s, hzQ]
      field_simp
    have h3 : P.toParams.dy s i / e.y i
        = P.Γ i * ((P.unitsAt e i).γ * (s.a i / e.a i - s.y i / e.y i)) := by
      have k1 : P.Γ i * (P.unitsAt e i).γ = P.γ i + P.μ i := by
        simp only [Params.unitsAt, Params.units]; field_simp
      rw [← mul_assoc, k1, div_eq_iff Y0.ne']
      have ha : s.a i = e.a i * (s.a i / e.a i) := (mul_div_cancel₀ _ A0.ne').symm
      have hy : s.y i = e.y i * (s.y i / e.y i) := (mul_div_cancel₀ _ Y0.ne').symm
      simp only [TwoStage.Params.dy]
      linear_combination P.α i * ha - (P.γ i + P.μ i) * hy + (s.a i / e.a i) * hdy
    have h4 : (s.x i / e.x i - 1) / (s.x i / e.x i) = 1 - 1 / (s.x i / e.x i) := by
      rw [sub_div, div_self (div_pos x0 X0).ne']
    simp only [D₀, M', F]
    rw [h2, h3, h4]
    linear_combination h1
  have key : ∀ q ∈ K.region P e ξ, base P c e q.1 i + D₀ q.1 ≤ flow P c e q.1 i ∧
      (base P c e q.1 i + D₀ q.1 = flow P c e q.1 i →
        q.1.x i = e.x i ∧ q.1.a i = e.a i ∧ q.1.z i = e.z i) := fun q hq => by
    have h1 := hbase q.1 hq.1
    obtain ⟨-, h2, h3⟩ := hF q.1 hq.1
    have h4 : 0 < c i * (P.Γ i * Params.size e i) := mul_pos (hc i) (mul_pos hΓ hS)
    have h5 := mul_nonneg h4.le h2
    refine ⟨by linarith, fun h => ?_⟩
    have h6 : c i * (P.Γ i * Params.size e i) * F q.1 = 0 := by linarith
    obtain ⟨r1, r2, r3⟩ := h3 ((mul_eq_zero.1 h6).resolve_left h4.ne')
    have g1 := (div_eq_one_iff_eq X0.ne').1 r1
    have g2 := (hQ1 _).1 r2
    have g3 := (div_eq_one_iff_eq Y0.ne').1 r3
    exact ⟨g1, by linarith [q.1.sum_eq_one i, e.sum_eq_one i], g2⟩
  refine ⟨fun q => c i * Params.size e i * (A₁ * S₁ (Q q.1) + A₂ * S₂ (M q.1))
      + ((q.2.1 i - 1) ^ 2 + (q.2.2 i - 1) ^ 2),
    fun q => D₀ q.1 - (2 * K.p₁ i * (q.2.1 i - 1) ^ 2 + 2 * K.p₂ i * (q.2.2 i - 1) ^ 2), ?_⟩
  have hEn : ∀ s ∈ P.domain, 0 ≤ A₁ * S₁ (Q s) ∧ 0 ≤ A₂ * S₂ (M s) := fun s hs =>
    ⟨mul_nonneg hA₁.le (hS₁0 _ (hQ0 s hs)), mul_nonneg hA₂.le (hS₂0 _ (hF s hs).1)⟩
  refine ⟨?_, ?_, fun v hv t ht hvt => ?_, fun q hq => ?_, ?_, fun q hq hx ha h0 => ?_,
    fun q hq => ?_, fun q hq h => ?_⟩
  · -- continuity
    refine ContinuousOn.add ?_ (Continuous.continuousOn (by fun_prop))
    exact ContinuousOn.comp (t := P.domain)
      (g := fun s => c i * Params.size e i * (A₁ * S₁ (Q s) + A₂ * S₂ (M s)))
      (continuousOn_const.mul ((continuousOn_const.mul (hS₁c.comp cQ.continuousOn hQ0)).add
        (continuousOn_const.mul (hS₂c.comp cM.continuousOn fun s hs => (hF s hs).1))))
      continuousOn_fst hdom
  · refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
    refine ContinuousOn.comp (t := P.domain) (g := D₀) ?_ continuousOn_fst hdom
    exact continuousOn_const.mul ((continuousOn_const.mul ((hσc.comp cQ.continuousOn hQ0).mul
      cQ'.continuousOn)).add (continuousOn_const.mul ((hτc.comp cM.continuousOn
        fun s hs => (hF s hs).1).mul cM'.continuousOn)))
  · -- the derivative
    have hs := Clock.hasDeriv_state hv ht
    have hin : K.input e (v t).1 i = 1 := by rw [Clock.input, hσ]; ring
    have d₁ := Clock.hasDeriv₁ hv ht i
    have d₂ := Clock.hasDeriv₂ hv ht i
    rw [hin] at d₁ d₂
    have dy := (Latency.State.hasDerivWithinAt_y hs i).div_const (e.y i)
    have dz := (((Latency.State.hasDerivWithinAt_z hs i).add_const (P.μ i / P.δ i)).div_const
      (Params.size e i)).div_const (P.unitsAt e i).zs
    have dQ : HasDerivWithinAt (fun τ => Q (v τ).1) (Q' (v t).1) (Ici 0) t := by rw [hQ]; exact dz
    have dM : HasDerivWithinAt (fun τ => M (v τ).1) (M' (v t).1) (Ici 0) t := by
      rw [hM]
      refine ((((dy.sub_const 1).const_mul c₀).const_sub d).add ((dQ.sub_const 1).const_mul c₁)).congr_deriv ?_
      rfl
    have e1 := ((hS₁ _ (hQ0 _ hvt.1)).comp_hasDerivWithinAt_of_eq t dQ rfl).const_mul A₁
    have e2 := ((hS₂ _ (hF _ hvt.1).1).comp_hasDerivWithinAt_of_eq t dM rfl).const_mul A₂
    have e3 := ((d₁.sub_const 1).pow 2).add ((d₂.sub_const 1).pow 2)
    refine (((e1.add e2).const_mul (c i * Params.size e i)).add e3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, D₀]
    ring
  · obtain ⟨h1, h2⟩ := hEn _ hq.1
    positivity
  · simp only [Clock.rest, Pi.one_apply]
    rw [hQe, hMe, hS₁1, hS₂1]; ring
  · obtain ⟨h1, h2⟩ := hEn _ hq.1
    have h3 := sq_nonneg (q.2.1 i - 1)
    have h4 := sq_nonneg (q.2.2 i - 1)
    have h5 := mul_nonneg hcS.le (add_nonneg h1 h2)
    have h6 : c i * Params.size e i * (A₁ * S₁ (Q q.1) + A₂ * S₂ (M q.1)) = 0 := by linarith
    have h7 := (mul_eq_zero.1 h6).resolve_left hcS.ne'
    have h8 : A₁ * S₁ (Q q.1) = 0 := by linarith
    have h9 : Q q.1 = 1 := by
      by_contra h
      exact (mul_pos hA₁ (hS₁p _ (hQ0 _ hq.1) h)).ne' h8
    have h10 : (q.2.1 i - 1) ^ 2 = 0 := by linarith
    have h11 : (q.2.2 i - 1) ^ 2 = 0 := by linarith
    exact ⟨hx, ha, (hQ1 _).1 h9, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h10),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h11)⟩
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

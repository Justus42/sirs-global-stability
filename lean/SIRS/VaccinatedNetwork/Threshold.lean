module

public import SIRS.VaccinatedNetwork.Extinction
public import SIRS.VaccinatedNetwork.Main

@[expose] public section

/-!
# Cities with two infectious stages and vaccination: the threshold

`unconditionalTheorem` and `thresholdTheorem` prove the two statements of
`SIRS/VaccinatedNetwork/ThresholdStatement.lean`.

* `isEndemic_unique`: for all rates there is at most one equilibrium with infection. It is reduced to the
  model with one stage of `SIRS/Model.lean`.
* `not_stable_diseaseFree`: for all rates, if `1 < R0`, the state without infection is not stable. Let `e`
  be the equilibrium with infection. Near the state without infection `x i` exceeds `e.x i` by a fixed
  amount. There the smallest of the numbers `a i / e.a i` and `y i / ((1 - θ) * e.y i)` grows, for a small
  `θ > 0`, so a solution with infection cannot stay there.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

namespace Params.Basic

variable (hP : P.Basic)

include hP

/-! ### Uniqueness of the equilibrium with infection -/

/-- An equilibrium with infection gives an endemic equilibrium of the reduced model. -/
theorem isEndemic_reduced (he : P.IsEndemic e) :
    P.reduced.IsEndemic (e.a, fun i => (P.drop i / P.x₀ i - 1) * e.a i) := by
  have hF := field_eq_zero_iff.1 he.2.2
  have hd := hP.endemic_mem_domain he
  have hy : ∀ i, e.y i = P.α i / (P.γ i + P.μ i) * e.a i := fun i => by
    have := (hP.γμ_pos i).ne'
    field_simp
    linarith [(hF i).2.1]
  have hx : ∀ i, SIRS.State.x (e.a, fun i => (P.drop i / P.x₀ i - 1) * e.a i) i
      = e.x i / P.x₀ i := fun i => by
    change 1 - e.a i - (P.drop i / P.x₀ i - 1) * e.a i = _
    have h1 := (hP.x₀_pos i).ne'
    have h2 := (hP.A_pos i).ne'
    have h3 := (hP.γμ_pos i).ne'
    have h4 : (P.δ i + P.μ i + P.ν i) * (P.drop i * e.a i)
        = P.δ i * (e.a i + e.y i) + (P.α i + P.κ i + P.μ i) * e.a i := by
      rw [hy i, Params.drop]; field_simp
    have h5 := balance he.2.2 i
    have h6 := hP.x₀_eq i
    have h7 : P.x₀ i - P.drop i * e.a i = e.x i :=
      mul_left_cancel₀ h2 (by linear_combination h6 - h4 + h5)
    rw [← h7]
    field_simp
    ring
  have : Nonempty ι := ⟨he.2.1.choose⟩
  refine ⟨⟨fun i => ?_, fun i => (hd i).2.1.le,
    fun i => mul_nonneg (hP.drop_gt i).le (hd i).2.1.le⟩, fun h => ?_, ?_⟩
  · rw [hx]
    exact div_nonneg (hd i).1.le (hP.x₀_pos i).le
  · obtain ⟨i⟩ := this
    exact (hd i).2.1.ne' (congrFun h i)
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change SIRS.State.x (e.a, fun i => (P.drop i / P.x₀ i - 1) * e.a i) i
        * ∑ j, P.x₀ i * P.toParams.W i j * e.a j - (P.α i + P.κ i + P.μ i) * e.a i = 0
      have h1 : ∑ j, P.x₀ i * P.toParams.W i j * e.a j = P.x₀ i * P.toParams.force e i := by
        rw [TwoStage.Params.force_eq hy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      have h2 := (hP.x₀_pos i).ne'
      rw [hx, h1, ← (hF i).1]
      field_simp
      ring
    · change (P.α i + P.κ i + P.μ i) * e.a i - (P.α i + P.κ i + P.μ i)
        / (P.drop i / P.x₀ i - 1) * ((P.drop i / P.x₀ i - 1) * e.a i) = 0
      have := (hP.drop_gt i).ne'
      field_simp
      ring

/-- **There is at most one equilibrium with infection**, for all rates. -/
theorem isEndemic_unique [DecidableEq ι] {e' : State ι} (he : P.IsEndemic e) (he' : P.IsEndemic e') :
    e' = e := by
  have h1 := hP.isEndemic_reduced he
  have h1' := hP.isEndemic_reduced he'
  have hR : 1 < P.reduced.R0 := by
    by_contra! h
    exact SIRS.not_isEndemic hP.reduced_valid h _ h1
  obtain ⟨d, -, hd, -⟩ := SIRS.exists_solution_tendsto hP.reduced_valid hR
  have h2 := (hd _ h1').trans (hd _ h1).symm
  have ha : ∀ i, e'.a i = e.a i := fun i => congrFun (congrArg Prod.fst h2) i
  refine state_ext fun i => ?_
  obtain ⟨-, k2, k3⟩ := field_eq_zero_iff.1 he.2.2 i
  obtain ⟨-, k2', k3'⟩ := field_eq_zero_iff.1 he'.2.2 i
  have hy : e'.y i = e.y i := by
    refine mul_left_cancel₀ (hP.γμ_pos i).ne' ?_
    rw [← k2, ← k2', ha i]
  have hx : e'.x i = e.x i := by
    have b1 := balance he.2.2 i
    have b2 := balance he'.2.2 i
    rw [ha i, hy] at b2
    exact mul_left_cancel₀ (hP.A_pos i).ne' (by linarith)
  exact ⟨hx, ha i, by linarith [e.sum_eq_one i, e'.sum_eq_one i, ha i]⟩

/-! ### The state without infection is not stable -/

/-- **If there is an equilibrium with infection, the state without infection is not stable**, for all
rates. -/
theorem not_stable_diseaseFree (he : P.IsEndemic e) :
    ¬ StableIn P.field (admissible ι) P.diseaseFree := by
  intro hstab
  have : Nonempty ι := ⟨he.2.1.choose⟩
  have hd := hP.endemic_mem_domain he
  have hF := field_eq_zero_iff.1 he.2.2
  -- a number `θ` and a neighbourhood in which `x i` exceeds `e.x i / (1 - θ)`
  obtain ⟨θ, ⟨hθ, hθ1⟩, hθ0⟩ : ∃ θ : ℝ, ((∀ i, e.x i < (1 - θ) * P.x₀ i) ∧ θ < 1) ∧ 0 < θ := by
    have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ i, e.x i < (1 - θ) * P.x₀ i := eventually_all.2 fun i => by
      have : Continuous fun θ : ℝ => (1 - θ) * P.x₀ i := by fun_prop
      refine (this.tendsto 0).eventually_const_lt ?_
      simpa using hP.x_lt_x₀ he i
    have h2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (∀ i, e.x i < (1 - θ) * P.x₀ i) ∧ θ < 1 :=
      nhdsWithin_le_nhds (h1.and (eventually_lt_nhds one_pos))
    exact (h2.and self_mem_nhdsWithin).exists
  have hθ2 : 0 < 1 - θ := by linarith
  let U : Set (State ι) := ⋂ i, {s | e.x i < (1 - θ) * s.x i}
  have hU : U ∈ 𝓝 P.diseaseFree := (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.mul (Latency.State.continuous_x i))).mem_nhds
      (mem_iInter.2 fun i => by
        change e.x i < (1 - θ) * P.diseaseFree.x i
        rw [hP.diseaseFree_x]; exact hθ i)
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨η, hη, hst⟩ := hstab ε hε
  -- a start with infection close to the state without infection
  obtain ⟨b, ⟨hb, hb1⟩, hb0⟩ : ∃ b : ℝ,
      (dist ((1 - b) • P.diseaseFree + b • e) P.diseaseFree < η ∧ b < 1) ∧ 0 < b := by
    have hs : Continuous fun b : ℝ => dist ((1 - b) • P.diseaseFree + b • e) P.diseaseFree := by
      fun_prop
    have h1 : ∀ᶠ b in 𝓝 (0 : ℝ), dist ((1 - b) • P.diseaseFree + b • e) P.diseaseFree < η :=
      (hs.tendsto 0).eventually_lt_const (by simpa using hη)
    have h2 : ∀ᶠ b in 𝓝[>] (0 : ℝ),
        dist ((1 - b) • P.diseaseFree + b • e) P.diseaseFree < η ∧ b < 1 :=
      nhdsWithin_le_nhds (h1.and (eventually_lt_nhds one_pos))
    exact (h2.and self_mem_nhdsWithin).exists
  let s₀ : State ι := (1 - b) • P.diseaseFree + b • e
  have hb2 : 0 ≤ 1 - b := by linarith
  have ha₀ : ∀ i, s₀.a i = b * e.a i := fun i => by
    change (1 - b) * 0 + b * e.a i = _; ring
  have hy₀ : ∀ i, s₀.y i = b * e.y i := fun i => by
    change (1 - b) * 0 + b * e.y i = _; ring
  have hz₀ : ∀ i, s₀.z i = (1 - b) * P.diseaseFree.z i + b * e.z i := fun i => rfl
  have hs₀ : s₀ ∈ admissible ι := fun i => by
    obtain ⟨c1, c2, c3, c4⟩ := hP.diseaseFree_mem i
    obtain ⟨d1, d2, d3, d4⟩ := he.1 i
    have hx₀ : s₀.x i = (1 - b) * P.diseaseFree.x i + b * e.x i := by
      have k1 := P.diseaseFree.sum_eq_one i
      have k2 := e.sum_eq_one i
      have k3 := s₀.sum_eq_one i
      have k4 : P.diseaseFree.a i = 0 := rfl
      have k5 : P.diseaseFree.y i = 0 := rfl
      rw [ha₀, hy₀, hz₀] at k3
      rw [k4, k5] at k1
      linear_combination k3 - (1 - b) * k1 - b * k2
    exact ⟨hx₀ ▸ add_nonneg (mul_nonneg hb2 c1) (mul_nonneg hb0.le d1),
      ha₀ i ▸ mul_nonneg hb0.le d2, hy₀ i ▸ mul_nonneg hb0.le d3,
      hz₀ i ▸ add_nonneg (mul_nonneg hb2 c4) (mul_nonneg hb0.le d4)⟩
  obtain ⟨u, hu0, hu, hadm, -⟩ := hP.hasSolutions _ hs₀
  have hclose := hst u hu (hu0 ▸ hs₀) (hu0 ▸ hb)
  -- the ratios `a i / e.a i` and `y i / ((1 - θ) * e.y i)`, with a minus sign
  let w : ι → ℝ := fun i => (1 - θ) * e.y i
  have hw : ∀ i, 0 < w i := fun i => mul_pos hθ2 (hd i).2.2.1
  let f : ι ⊕ ι → State ι → ℝ := Sum.elim (fun i s => -(s.a i / e.a i)) fun i s => -(s.y i / w i)
  let d : ι ⊕ ι → State ι → ℝ := Sum.elim (fun i s => -(P.toParams.da s i / e.a i))
    fun i s => -(P.toParams.dy s i / w i)
  have cF := P.contDiff_field.continuous
  have hf : ∀ k, Continuous (f k) := by
    rintro (i | i)
    · exact ((Latency.State.continuous_a i).div_const _).neg
    · exact ((Latency.State.continuous_y i).div_const _).neg
  have hdc : ∀ k, Continuous (d k) := by
    rintro (i | i)
    · exact (((Latency.State.continuous_a i).comp cF).div_const _).neg
    · exact (((Latency.State.continuous_y i).comp cF).div_const _).neg
  have hder : ∀ k t, 0 ≤ t → HasDerivWithinAt (fun τ => f k (u τ)) (d k (u t)) (Ici 0) t := by
    rintro (i | i) t ht
    · exact ((Latency.State.hasDerivWithinAt_a (hu t ht) i).div_const _).neg
    · exact ((Latency.State.hasDerivWithinAt_y (hu t ht) i).div_const _).neg
  -- the smallest ratio grows
  have hneg : ∀ s ∈ admissible ι, s ∈ U → ∀ k, f k s < 0 → (∀ j, f j s ≤ f k s) → d k s < 0 := by
    intro s hs hsU k hk hmax
    obtain ⟨m, hm⟩ : ∃ m, m = -f k s := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; linarith
    have h1 : ∀ j, m * e.a j ≤ s.a j := fun j => by
      have h : -(s.a j / e.a j) ≤ f k s := hmax (Sum.inl j)
      rw [← le_div_iff₀ (hd j).2.1]; linarith
    have h2 : ∀ j, m * w j ≤ s.y j := fun j => by
      have h : -(s.y j / w j) ≤ f k s := hmax (Sum.inr j)
      rw [← le_div_iff₀ (hw j)]; linarith
    rcases k with i | i
    · have h3 : m * ((1 - θ) * P.toParams.force e i) ≤ P.toParams.force s i := by
        simp only [TwoStage.Params.force, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h4 := mul_le_mul_of_nonneg_left (h1 j) (hP.WA_nonneg i j)
        have h5 := mul_le_mul_of_nonneg_left (h2 j) (hP.WI_nonneg i j)
        have h6 : 0 ≤ θ * (P.WA i j * (m * e.a j)) :=
          mul_nonneg hθ0.le (mul_nonneg (hP.WA_nonneg i j) (mul_pos hm0 (hd j).2.1).le)
        simp only [w] at h5
        linarith
      have h4 : e.x i < (1 - θ) * s.x i := mem_iInter.1 hsU i
      have h5 : s.a i = m * e.a i := by
        have h : m = s.a i / e.a i := by rw [hm]; exact neg_neg _
        rw [h, div_mul_cancel₀ _ (hd i).2.1.ne']
      have hfe : 0 < P.toParams.force e i := by
        have h := (hF i).1
        have h' := mul_pos (hP.r_pos i) (hd i).2.1
        rw [← h] at h'
        exact pos_of_mul_pos_right h' (hd i).1.le
      have h6 := mul_le_mul_of_nonneg_left h3 (hs i).1
      have h7 := mul_lt_mul_of_pos_right h4 (mul_pos hm0 hfe)
      refine neg_neg_of_pos (div_pos ?_ (hd i).2.1)
      have h8 : (P.α i + P.κ i + P.μ i) * s.a i = e.x i * (m * P.toParams.force e i) := by
        rw [h5]; linear_combination -m * (hF i).1
      simp only [TwoStage.Params.da]
      linarith
    · have h5 : s.y i = m * w i := by
        have h : m = s.y i / w i := by rw [hm]; exact neg_neg _
        rw [h, div_mul_cancel₀ _ (hw i).ne']
      refine neg_neg_of_pos (div_pos ?_ (hw i))
      have h6 := mul_le_mul_of_nonneg_left (h1 i) (hP.α_pos i).le
      have h7 : 0 < θ * (m * ((P.γ i + P.μ i) * e.y i)) :=
        mul_pos hθ0 (mul_pos hm0 (mul_pos (hP.γμ_pos i) (hd i).2.2.1))
      have h8 : P.α i * (m * e.a i) = m * ((P.γ i + P.μ i) * e.y i) := by
        linear_combination m * (hF i).2.1
      simp only [TwoStage.Params.dy, h5, w]
      linarith
  have huU : ∀ t, 0 ≤ t → u t ∈ U := fun t ht => hball (hclose t ht).le
  have hstart : ∀ k, f k (u 0) ≤ -b := by
    rw [hu0]
    rintro (i | i)
    · change -(s₀.a i / e.a i) ≤ -b
      rw [ha₀, mul_div_cancel_right₀ _ (hd i).2.1.ne']
    · change -(s₀.y i / w i) ≤ -b
      rw [neg_le_neg_iff, le_div_iff₀ (hw i), hy₀]
      have := mul_pos hθ0 (mul_pos hb0 (hd i).2.2.1)
      simp only [w]
      linarith
  have hlow : ∀ t, 0 ≤ t → ∀ k, f k (u t) ≤ -b := fun t ht k =>
    le_of_faces_neg (t₀ := 0) hder (fun τ hτ hle k hk => hneg _ (hadm τ hτ) (huU τ hτ) k
      (by rw [hk]; linarith) fun j => (hle j).trans hk.ge) hstart ht k
  -- it would exceed every bound
  obtain ⟨i₀⟩ := this
  have hK : IsCompact (admissible ι ∩ (Metric.closedBall P.diseaseFree ε ∩ ⋂ k, {s | f k s ≤ -b})) :=
    Latency.isCompact_admissible.inter_right (Metric.isClosed_closedBall.inter
      (isClosed_iInter fun k => isClosed_le (hf k) continuous_const))
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_faces_neg (t₀ := 0) (c := -(1 / e.a i₀)) hK hf hdc
    (fun s hs k _ hmax => hneg s hs.1 (hball hs.2.1) k
      ((mem_iInter.1 hs.2.2 k).trans_lt (by linarith)) hmax)
    (fun t ht => ⟨hadm t ht, (hclose t ht).le, mem_iInter.2 fun k => hlow t ht k⟩) hder
  have h1 : -((u t).a i₀ / e.a i₀) < -(1 / e.a i₀) := hlt (Sum.inl i₀)
  have h2 := (div_lt_div_iff_of_pos_right (hd i₀).2.1).1 (neg_lt_neg_iff.1 h1)
  linarith [(u t).sum_eq_one i₀, (hadm t ht i₀).1, (hadm t ht i₀).2.2.1, (hadm t ht i₀).2.2.2]

/-! ### The theorems -/

/-- **The whole threshold behaviour**, if every equilibrium with infection is globally stable. -/
theorem thresholdLaw [DecidableEq ι] (h : ∀ e, P.IsEndemic e → P.GloballyStable e) :
    ThresholdLaw P.field (admissible ι) P.toParams.infected P.diseaseFree P.R0 := by
  refine ⟨hP.hasSolutions, fun hR => ⟨fun e he hI hF => hP.not_isEndemic hR e ⟨he, hI, hF⟩,
    hP.extinction_of_R0_le_one hR⟩, fun hR => ?_⟩
  obtain ⟨e, he⟩ := hP.exists_isEndemic hR
  obtain ⟨h1, h2, h3⟩ := h e he
  exact ⟨hP.not_stable_diseaseFree he, fun u hu h0 hI => hP.tendsto_of_not_infected hu h0 hI,
    e, he.1, he.2.1, he.2.2, fun e' ha hI hF => h1 e' ⟨ha, hI, hF⟩, h2, h3⟩

end Params.Basic

/-- **The theorem for all rates**, exactly as stated in `SIRS/VaccinatedNetwork/ThresholdStatement.lean`.
-/
theorem unconditionalTheorem : UnconditionalTheorem := fun _ _ hP =>
  ⟨hP.hasSolutions, fun hR => ⟨hP.not_isEndemic hR, hP.extinction_of_R0_le_one hR⟩, fun hR => by
    obtain ⟨e, he⟩ := hP.exists_isEndemic hR
    exact ⟨hP.not_stable_diseaseFree he, fun u hu h0 hI => hP.tendsto_of_not_infected hu h0 hI,
      e, he, fun e' he' => hP.isEndemic_unique he he'⟩⟩

/-- **The whole threshold behaviour under (d) or (e')**, exactly as stated in
`SIRS/VaccinatedNetwork/ThresholdStatement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP hC =>
  hP.thresholdLaw fun _ he => globallyStable hP he fun i => (hC i).imp_right fun h =>
    hP.condE_of_condE' i (Params.isEndemic_ratio hP.toBasic he i).1 (Params.isEndemic_ratio hP.toBasic he i).2 h

end SIRS.VaccinatedNetwork

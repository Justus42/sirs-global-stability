module

public import SIRS.Threshold.Statement
public import SIRS.Threshold.Subinvariant
public import SIRS.Dynamics.Convergence
public import SIRS.FastWaning.Barrier

@[expose] public section

/-!
# `R0 ≤ 1`: the disease dies out

The result is known: Gatti and Como (arXiv:2604.21065), Theorem 2, with the function `∑ v i / γ i * y i`
and LaSalle's principle. The proof here differs because Mathlib has no LaSalle principle: with the
weights `v` of `Subinvariant.lean` the largest ratio `y i / v i` decreases strictly as long as anybody
is infected, also if `R0 = 1`. In the city `i` where it is attained, `y i' ≤ -γ i * y i * (y i + z i)`.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι} {u : ℝ → State ι} {v : ι → ℝ}

/-- In the city with the largest ratio `y i / v i = c` the infection decreases. -/
theorem dy_le_of_max (hP : P.Valid) (hvW : ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i) {s : State ι}
    (hs : s.Admissible) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ j, s.y j ≤ c * v j) {i : ι}
    (hi : s.y i = c * v i) : P.dy s i ≤ -(P.γ i * s.y i * (s.y i + s.z i)) := by
  have h1 : ∑ j, P.W i j * s.y j ≤ P.γ i * s.y i := by
    calc ∑ j, P.W i j * s.y j ≤ ∑ j, c * (P.W i j * v j) := Finset.sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_left (hle j) (hP.irreducible.nonneg i j)
          linarith
      _ = c * ∑ j, P.W i j * v j := (Finset.mul_sum _ _ _).symm
      _ ≤ c * (P.γ i * v i) := mul_le_mul_of_nonneg_left (hvW i) hc
      _ = P.γ i * s.y i := by rw [hi]; ring
  have h2 := mul_le_mul_of_nonneg_left h1 (hs.x_nonneg i)
  have h3 : s.x i = 1 - s.y i - s.z i := rfl
  simp only [Params.dy]
  rw [h3] at h2 ⊢
  linarith

/-- The derivative of `y i / v i` is negative where this ratio is largest and positive. -/
theorem dy_div_neg (hP : P.Valid) (hv : ∀ i, 0 < v i)
    (hvW : ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i) {s : State ι} (hs : s.Admissible) {i : ι}
    (hpos : 0 < s.y i / v i) (hmax : ∀ j, s.y j / v j ≤ s.y i / v i) : P.dy s i / v i < 0 := by
  have hyi : 0 < s.y i := (div_pos_iff_of_pos_right (hv i)).1 hpos
  have h1 := dy_le_of_max hP hvW hs hpos.le (fun j => (div_le_iff₀ (hv j)).1 (hmax j))
    (div_mul_cancel₀ _ (hv i).ne').symm
  have h2 : 0 < P.γ i * s.y i * (s.y i + s.z i) :=
    mul_pos (mul_pos (hP.γ_pos i) hyi) (add_pos_of_pos_of_nonneg hyi (hs.z_nonneg i))
  exact div_neg_of_neg_of_pos (by linarith) (hv i)

theorem hasDerivWithinAt_ratio_Ici (hu : P.IsSolution u) {t₀ : ℝ} (h0 : 0 ≤ t₀) (k : ι) (t : ℝ)
    (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun τ => (u τ).y k / v k) (P.dy (u t) k / v k) (Ici t₀) t :=
  ((State.hasDerivWithinAt_y (hu t (h0.trans ht)) k).div_const _).mono (Ici_subset_Ici.2 h0)

/-- A bound `y i ≤ c * v i` for all cities stays true. -/
theorem ratio_y_le (hP : P.Valid) (hv : ∀ i, 0 < v i)
    (hvW : ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i) (hu : P.IsSolution u) (h0 : (u 0).Admissible)
    {c t₀ : ℝ} (hc : 0 < c) (ht₀ : 0 ≤ t₀) (hstart : ∀ i, (u t₀).y i / v i ≤ c) {t : ℝ}
    (ht : t₀ ≤ t) (i : ι) : (u t).y i / v i ≤ c :=
  le_of_faces_neg (f := fun i (s : State ι) => s.y i / v i) (d := fun i s => P.dy s i / v i)
    (hasDerivWithinAt_ratio_Ici hu ht₀)
    (fun τ hτ hle k hk => dy_div_neg hP hv hvW (hu.admissible hP.nonneg h0 (ht₀.trans hτ))
      (by rw [hk]; exact hc) fun j => (hle j).trans hk.ge) hstart ht i

theorem hasDerivWithinAt_z_Ici (hu : P.IsSolution u) {t₀ : ℝ} (h0 : 0 ≤ t₀) (k : ι) (t : ℝ)
    (ht : t₀ ≤ t) : HasDerivWithinAt (fun τ => (u τ).z k) (P.dz (u t) k) (Ici t₀) t :=
  (State.hasDerivWithinAt_z (hu t (h0.trans ht)) k).mono (Ici_subset_Ici.2 h0)

/-- If `γ i * y i < δ i * c` from time `t₀` on, then a bound `z i ≤ c` stays true. -/
theorem z_le_of_y (hu : P.IsSolution u) {c t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hy : ∀ t, t₀ ≤ t → ∀ i, P.γ i * (u t).y i < P.δ i * c) (hstart : ∀ i, (u t₀).z i ≤ c) {t : ℝ}
    (ht : t₀ ≤ t) (i : ι) : (u t).z i ≤ c :=
  le_of_faces_neg (f := fun i (s : State ι) => s.z i) (d := fun i s => P.dz s i)
    (hasDerivWithinAt_z_Ici hu ht₀)
    (fun τ hτ _ k hk => by
      simp only [Params.dz, hk]
      linarith [hy τ hτ k]) hstart ht i

/-- A small `a > 0`: `y i ≤ a * v i` for all `i` implies `y i < ε` and `γ i * y i < δ i * ε`. -/
theorem exists_small_ratio (hP : P.Valid) (hv : ∀ i, 0 < v i) {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, ∀ (r : ι → ℝ), (∀ i, r i / v i ≤ a) → ∀ i, r i < ε ∧ P.γ i * r i < P.δ i * ε := by
  have h1 : ∀ i, ∀ᶠ a in 𝓝[>] (0 : ℝ), a * v i < ε ∧ P.γ i * (a * v i) < P.δ i * ε := fun i => by
    have c1 : Tendsto (fun a : ℝ => a * v i) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun a : ℝ => a * v i := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have c2 : Tendsto (fun a : ℝ => P.γ i * (a * v i)) (𝓝[>] 0) (𝓝 0) := by
      simpa using c1.const_mul (P.γ i)
    exact (c1.eventually_lt_const hε).and (c2.eventually_lt_const (mul_pos (hP.δ_pos i) hε))
  obtain ⟨a, ha, ha0⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
  refine ⟨a, ha0, fun r hr i => ?_⟩
  have h2 := (div_le_iff₀ (hv i)).1 (hr i)
  exact ⟨h2.trans_lt (ha i).1, (mul_le_mul_of_nonneg_left h2 (hP.γ_pos i).le).trans_lt (ha i).2⟩

/-- Distance to the disease-free state. -/
theorem dist_diseaseFree_lt {s : State ι} (hs : s.Admissible) {ε : ℝ} (hε : 0 < ε) :
    dist s (diseaseFree ι) < ε ↔ ∀ i, s.y i < ε ∧ s.z i < ε := by
  have h1 : ∀ i, dist (s.1 i) ((diseaseFree ι).1 i) = s.y i := fun i => by
    simp only [diseaseFree, Real.dist_eq, Pi.zero_apply, sub_zero]
    exact abs_of_nonneg (hs.y_nonneg i)
  have h2 : ∀ i, dist (s.2 i) ((diseaseFree ι).2 i) = s.z i := fun i => by
    simp only [diseaseFree, Real.dist_eq, Pi.zero_apply, sub_zero]
    exact abs_of_nonneg (hs.z_nonneg i)
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε, ← forall_and]
  simp only [h1, h2]

/-- **Stability of the disease-free state if `R0 ≤ 1`.** -/
theorem lyapunovStable_diseaseFree [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    LyapunovStable P (diseaseFree ι) := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hP hR
  intro ε hε
  obtain ⟨a, ha, hsmall⟩ := exists_small_ratio hP hv (half_pos hε)
  -- a start with `y i < η` has `y i / v i ≤ a`
  obtain ⟨η, hη, hηa⟩ : ∃ η > 0, ∀ i, η ≤ a * v i := by
    have h1 : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ a * v i := fun i =>
      nhdsWithin_le_nhds (eventually_le_nhds (mul_pos ha (hv i)))
    obtain ⟨η, h2, h3⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
    exact ⟨η, h3, h2⟩
  refine ⟨min η (ε / 2), lt_min hη (half_pos hε), fun u hu h0 hd t ht => ?_⟩
  have hd' := (dist_diseaseFree_lt h0 (lt_min hη (half_pos hε))).1 hd
  have hy : ∀ τ, 0 ≤ τ → ∀ i, (u τ).y i / v i ≤ a := fun τ hτ =>
    ratio_y_le hP hv hvW hu h0 ha le_rfl
      (fun i => (div_le_iff₀ (hv i)).2 (((hd' i).1.le.trans (min_le_left _ _)).trans (hηa i))) hτ
  have hz := z_le_of_y hu le_rfl (fun τ hτ i => (hsmall _ (hy τ hτ) i).2)
    (fun i => ((hd' i).2.trans_le (min_le_right _ _)).le) ht
  exact (dist_diseaseFree_lt (hu.admissible hP.nonneg h0 ht) hε).2 fun i =>
    ⟨(hsmall _ (hy t ht) i).1.trans (half_lt_self hε), (hz i).trans_lt (half_lt_self hε)⟩

/-- If `y` gets and stays small, so does `z`: convergence to the disease-free state. -/
theorem tendsto_diseaseFree_of_y (hP : P.Valid) (hu : P.IsSolution u) (h0 : (u 0).Admissible)
    (hy : ∀ ε > 0, ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i, (u t).y i < ε ∧ P.γ i * (u t).y i < P.δ i * ε) :
    Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨T, hT, hyT⟩ := hy (ε / 2) (half_pos hε)
  have hadm : ∀ t, T ≤ t → (u t).Admissible := fun t ht =>
    hu.admissible hP.nonneg h0 (hT.trans ht)
  -- `z` gets below `ε / 2`
  obtain ⟨T₁, hT₁, hyT₁⟩ := hy (ε / 4) (by positivity)
  let K : Set (State ι) := {s | s.Admissible} ∩ ⋂ i, {s | P.γ i * s.y i ≤ P.δ i * (ε / 4)}
  have hK : IsCompact K := isCompact_admissible.inter_right
    (isClosed_iInter fun i => isClosed_le (continuous_const.mul (State.continuous_y i))
      continuous_const)
  have hTT : T ≤ max T T₁ := le_max_left _ _
  obtain ⟨T', hT'', hzT⟩ := exists_lt_of_faces_neg (f := fun i (s : State ι) => s.z i)
    (d := fun i s => P.dz s i) (u := u) (t₀ := max T T₁) (c := ε / 2) hK State.continuous_z
    (fun k => (continuous_const.mul (State.continuous_y k)).sub
      (continuous_const.mul (State.continuous_z k)))
    (fun s hs k hk _ => by
      have h1 : P.γ k * s.y k ≤ P.δ k * (ε / 4) := mem_iInter.1 hs.2 k
      have h2 := mul_le_mul_of_nonneg_left hk (hP.δ_pos k).le
      have h3 := mul_pos (hP.δ_pos k) hε
      simp only [Params.dz]
      linarith)
    (fun t ht => ⟨hadm t (hTT.trans ht), mem_iInter.2 fun i =>
      (hyT₁ t ((le_max_right _ _).trans ht) i).2.le⟩)
    (hasDerivWithinAt_z_Ici hu (hT.trans hTT))
  have hT' : T ≤ T' := hTT.trans hT''
  refine ⟨T', fun t ht => (dist_diseaseFree_lt (hadm t (hT'.trans ht)) hε).2 fun i => ⟨?_, ?_⟩⟩
  · exact (hyT t (hT'.trans ht) i).1.trans (half_lt_self hε)
  · exact (z_le_of_y hu (hT.trans hT') (fun τ hτ i => (hyT τ (hT'.trans hτ) i).2)
      (fun i => (hzT i).le) ht i).trans_lt (half_lt_self hε)

/-- **Extinction if `R0 ≤ 1`**: every admissible solution converges to the disease-free state. -/
theorem tendsto_diseaseFree [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) (hu : P.IsSolution u)
    (h0 : (u 0).Admissible) : Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hP hR
  refine tendsto_diseaseFree_of_y hP hu h0 fun ε hε => ?_
  obtain ⟨a, ha, hsmall⟩ := exists_small_ratio hP hv hε
  obtain ⟨T, hT, hyT⟩ := exists_lt_of_faces_neg (f := fun i (s : State ι) => s.y i / v i)
    (d := fun i s => P.dy s i / v i) (u := u) (t₀ := 0) (c := a) isCompact_admissible
    (fun k => (State.continuous_y k).div_const _)
    (fun k => ((continuous_apply k).comp
      (continuous_fst.comp P.contDiff_field.continuous)).div_const _)
    (fun s hs k hk hmax => dy_div_neg hP hv hvW hs (ha.trans_le hk) hmax)
    (fun t ht => hu.admissible hP.nonneg h0 ht) (hasDerivWithinAt_ratio_Ici hu le_rfl)
  exact ⟨T, hT, fun t ht => hsmall _
    (ratio_y_le hP hv hvW hu h0 ha hT (fun i => (hyT i).le) ht)⟩

/-- **If `R0 ≤ 1`, there is no endemic equilibrium.** -/
theorem not_isEndemic [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) (e : State ι) :
    ¬ P.IsEndemic e := fun he => he.y_ne_zero <| by
  have h1 := tendsto_diseaseFree hP hR (P.isSolution_const he.stationary) he.admissible
  rw [tendsto_nhds_unique tendsto_const_nhds h1]
  rfl

/-- **Without infection at the start there is none later**, and the immune fractions decay. This
holds for all rates, also if `1 < R0`. -/
theorem tendsto_diseaseFree_of_y_eq_zero (hP : P.Valid) (hu : P.IsSolution u)
    (h0 : (u 0).Admissible) (hy : (u 0).y = 0) : Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  let w : ℝ → State ι := fun t => (0, fun i => (u 0).z i * Real.exp (-P.δ i * t))
  have hwy : ∀ t i, (w t).y i = 0 := fun _ _ => rfl
  have hw : P.IsSolution w := fun t _ => by
    have h1 : P.field (w t) = (0, fun i => (u 0).z i * (Real.exp (-P.δ i * t) * -P.δ i)) := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change P.dy (w t) i = 0
        simp [Params.dy, hwy]
      · change P.dz (w t) i = _
        simp only [Params.dz, hwy, mul_zero, zero_sub]
        change -(P.δ i * ((u 0).z i * Real.exp (-P.δ i * t))) = _
        ring
    rw [h1]
    refine (HasDerivAt.prodMk (hasDerivAt_const t (0 : ι → ℝ))
      (hasDerivAt_pi.2 fun i => ?_)).hasDerivWithinAt
    have h2 : HasDerivAt (fun τ => Real.exp (-P.δ i * τ)) (Real.exp (-P.δ i * t) * -P.δ i) t := by
      simpa using ((hasDerivAt_id t).const_mul (-P.δ i)).exp
    exact h2.const_mul _
  have huw : u 0 = w 0 := Prod.ext hy (funext fun i => by simp [w, State.z])
  refine tendsto_diseaseFree_of_y hP hu h0 fun ε hε => ⟨0, le_rfl, fun t ht i => ?_⟩
  rw [hu.eq_of_eq hw huw ht, hwy, mul_zero]
  exact ⟨hε, mul_pos (hP.δ_pos i) hε⟩

end SIRS

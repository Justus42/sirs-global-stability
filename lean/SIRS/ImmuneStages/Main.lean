module

public import SIRS.ImmuneStages.LyapunovV
public import SIRS.Global.Weights

@[expose] public section

/-!
# The threshold theorem with two stages of immunity

`ImmuneStages.thresholdTheorem`: a proof of `ImmuneStages.ThresholdTheorem` as stated in
`SIRS/ImmuneStages/Statement.lean`. `ImmuneStages.exists_lyapunov_function`: the function `V`
written out.

For `R0 ≤ 1`: there are `v i > 0` that the infection does not enlarge. The largest of the numbers
`y i / v i`, `b₁ i * z₁ i` and `b₂ i * z₂ i` decreases, for suitable `b₁ i, b₂ i > 0`.
-/

open Set Filter Topology

namespace SIRS.ImmuneStages

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-! ### `1 < R0` -/

/-- An admissible equilibrium with infection has positive fractions in every city. -/
theorem inner_of_equilibrium (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : e ∈ (fractions ι).inner :=
  inner_of_infected hP (solves_const hF) he hI one_pos

/-- The weights `c i` of `V`. -/
theorem exists_weights (hP : P.Valid) (hI : e ∈ infected ι) (he : e ∈ (fractions ι).inner) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i) := by
  have : Nonempty ι := ⟨hI.choose⟩
  have he' := mem_inner.1 he
  exact exists_balancing_weights (A := fun i j => e.x i * P.W i j * e.y j) hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (he' i).1.le (hP.W_nonneg i j)) (he' j).2.1.le)
    fun i j h => mul_pos (mul_pos (he' i).1 h) (he' j).2.1

/-- **The function `V`.** Let `e = (x*, y*, z₁*, z₂*)` be an admissible equilibrium with infection.
There are `c i > 0` such that the matrix `c i * x* i * W i j * y* j` has equal row and column sums,
and for all such `c` the function `V` written out below has the following properties on the states
with positive fractions in every city: `V ≥ 0`, and `V = 0` only at `e`; the derivative `V'` of `V`
along the model is `≤ 0`, and `V' = 0` only at `e`. Every admissible solution with infection at time
`0` consists of such states for `t > 0`. An explicit formula for `V'` is `ImmuneStages.Vdot_eq`. -/
theorem exists_lyapunov_function (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i)) ∧
    ∀ c : ι → ℝ, (∀ i, 0 < c i) →
      (∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i)) →
      ∃ V V' : State ι → ℝ,
        (∀ s, V s = ∑ i, c i * ((e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i)
              * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
            + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
            + e.y i * e.z₁ i / (e.z₁ i + e.z₂ i)
              * (s.z₁ i - e.z₁ i - e.z₁ i * Real.log (s.z₁ i / e.z₁ i))
            + e.z₁ i * (s.z₂ i - e.z₂ i - e.z₂ i * Real.log (s.z₂ i / e.z₂ i)))) ∧
        (∀ s : State ι, (∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z₁ i ∧ 0 < s.z₂ i) →
          0 ≤ V s ∧ (V s = 0 ↔ s = e) ∧ V' s ≤ 0 ∧ (V' s = 0 ↔ s = e)) ∧
        ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ infected ι → ∀ t, 0 < t →
          (∀ i, 0 < (u t).x i ∧ 0 < (u t).y i ∧ 0 < (u t).z₁ i ∧ 0 < (u t).z₂ i) ∧
          HasDerivAt (fun τ => V (u τ)) (V' (u t)) t := by
  have hin := inner_of_equilibrium hP he hI hF
  refine ⟨exists_weights hP hI hin, fun c hc0 hc => ⟨(fractions ι).V (weight c e) e,
    (fractions ι).Vdot P.field (weight c e) e, V_eq c e, fun s hs => ?_,
    fun u hu h0 hI t ht => ?_⟩⟩
  · have hs' := mem_inner.2 hs
    rcases eq_or_ne s e with rfl | hne
    · simp [Fractions.V_self hs', Fractions.Vdot_self hs']
    · have h1 := Fractions.V_pos (weight_pos hc0 hin) hin hs' hne
      have h2 := Vdot_neg hP hc0 hF hc hin hs' hne
      exact ⟨h1.le, iff_of_false h1.ne' hne, h2.le, iff_of_false h2.ne hne⟩
  · have hut := inner_of_infected hP hu h0 hI ht
    exact ⟨mem_inner.1 hut, (Fractions.hasDerivWithinAt_V hu hin ht.le hut).hasDerivAt
      (Ici_mem_nhds ht)⟩

/-- **The endemic equilibrium** is stable and attracts every admissible solution with infection. -/
theorem stable_and_tendsto (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : StableIn P.field (admissible ι) e ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ infected ι →
        Tendsto u atTop (𝓝 e) := by
  have hin := inner_of_equilibrium hP he hI hF
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hI hin
  have hneg : ∀ s ∈ (fractions ι).inner, s ≠ e →
      (fractions ι).Vdot P.field (weight c e) e s < 0 := fun s hs hne =>
    Vdot_neg hP hc0 hF hc hin hs hne
  refine ⟨Fractions.stableIn (weight_pos hc0 hin) hin hneg fun u hu h0 h1 t ht => ?_,
    fun u hu h0 h1 => Fractions.tendsto P.contDiff_field.continuous (weight_pos hc0 hin) hin hneg
      hu fun t ht => inner_of_infected hP hu h0 h1 ht⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact h1
  · obtain ⟨i, -⟩ := hI
    exact inner_of_infected hP hu h0 ⟨i, (mem_inner.1 h1 i).2.1.ne'⟩ ht

/-! ### `R0 ≤ 1` -/

/-- In the city with the largest ratio `y i / v i` the infection decreases. -/
theorem dy_neg_of_max (hP : P.Valid) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hvW : ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i) {s : State ι} (hs : s ∈ admissible ι) {i : ι}
    (hpos : 0 < s.y i / v i) (hmax : ∀ j, s.y j / v j ≤ s.y i / v i) : P.dy s i < 0 := by
  have hy : 0 < s.y i := (div_pos_iff_of_pos_right (hv i)).1 hpos
  have h1 : ∑ j, P.W i j * s.y j ≤ P.γ i * s.y i := by
    calc ∑ j, P.W i j * s.y j ≤ ∑ j, s.y i / v i * (P.W i j * v j) :=
          Finset.sum_le_sum fun j _ => by
            have := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv j)).1 (hmax j)) (hP.W_nonneg i j)
            linarith
      _ = s.y i / v i * ∑ j, P.W i j * v j := (Finset.mul_sum _ _ _).symm
      _ ≤ s.y i / v i * (P.γ i * v i) := mul_le_mul_of_nonneg_left (hvW i) hpos.le
      _ = _ := by have := (hv i).ne'; field_simp
  have h2 := mul_le_mul_of_nonneg_left h1 (hs i).1
  have h3 : s.x i ≤ 1 - s.y i := by linarith [s.sum_eq_one i, (hs i).2.2.1, (hs i).2.2.2]
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos (hP.γ_pos i) hy).le
  have h5 := mul_pos (mul_pos (hP.γ_pos i) hy) hy
  simp only [Params.dy]
  linarith

/-- **Extinction if `R0 ≤ 1`**: the disease-free state is stable and attracts every admissible
solution. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    StableIn P.field (admissible ι) (diseaseFree ι) ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
        Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hP.reduced (hP.R0_eq ▸ hR)
  replace hvW : ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i := hvW
  have hγ := hP.γ_pos
  have hδ₁ := hP.δ₁_pos
  have hδ₂ := hP.δ₂_pos
  let b₁ : ι → ℝ := fun i => P.δ₁ i / (2 * P.γ i * v i)
  have hb₁ : ∀ i, 0 < b₁ i := fun i => div_pos (hδ₁ i) (mul_pos (mul_pos two_pos (hγ i)) (hv i))
  let b₂ : ι → ℝ := fun i => b₁ i * P.δ₂ i / (2 * P.δ₁ i)
  have hb₂ : ∀ i, 0 < b₂ i := fun i => div_pos (mul_pos (hb₁ i) (hδ₂ i)) (mul_pos two_pos (hδ₁ i))
  have hF := P.contDiff_field.continuous
  have hdy : ∀ i, Continuous fun s => P.dy s i := fun i => (State.continuous_y i).comp hF
  have hdz₁ : ∀ i, Continuous fun s => P.dz₁ s i := fun i => (State.continuous_z₁ i).comp hF
  have hdz₂ : ∀ i, Continuous fun s => P.dz₂ s i := fun i => (State.continuous_z₂ i).comp hF
  refine extinction (κ := ι ⊕ ι ⊕ ι) (K := admissible ι)
    (f := Sum.elim (fun i s => s.y i / v i)
      (Sum.elim (fun i s => b₁ i * s.z₁ i) fun i s => b₂ i * s.z₂ i))
    (d := Sum.elim (fun i s => P.dy s i / v i)
      (Sum.elim (fun i s => b₁ i * P.dz₁ s i) fun i s => b₂ i * P.dz₂ s i))
    isCompact_admissible ?_ ?_ ?_ ?_ ?_ ?_ fun u hu h0 t ht => stays_admissible hP hu h0 ht
  · rintro (i | i | i)
    · exact (State.continuous_y i).div_const _
    · exact continuous_const.mul (State.continuous_z₁ i)
    · exact continuous_const.mul (State.continuous_z₂ i)
  · rintro (i | i | i)
    · exact (hdy i).div_const _
    · exact continuous_const.mul (hdz₁ i)
    · exact continuous_const.mul (hdz₂ i)
  · rintro u hu (i | i | i) t ht
    · exact (State.hasDerivWithinAt_y (hu t ht) i).div_const _
    · exact (State.hasDerivWithinAt_z₁ (hu t ht) i).const_mul _
    · exact (State.hasDerivWithinAt_z₂ (hu t ht) i).const_mul _
  · rintro s hs (i | i | i) hpos hmax
    · -- the infected fraction
      exact div_neg_of_neg_of_pos (dy_neg_of_max hP hv hvW hs hpos fun j => hmax (Sum.inl j)) (hv i)
    · -- the first stage of immunity
      replace hpos : 0 < b₁ i * s.z₁ i := hpos
      have h1 : s.y i / v i ≤ b₁ i * s.z₁ i := hmax (Sum.inl i)
      change b₁ i * P.dz₁ s i < 0
      have hz : 0 < s.z₁ i := pos_of_mul_pos_right hpos (hb₁ i).le
      refine mul_neg_of_pos_of_neg (hb₁ i) ?_
      have h2 : P.γ i * s.y i ≤ P.δ₁ i * s.z₁ i / 2 := by
        refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv i)).1 h1) (hγ i).le).trans
          (le_of_eq ?_)
        have := (hγ i).ne'
        have := (hv i).ne'
        simp only [b₁]
        field_simp
      have h4 := mul_pos (hδ₁ i) hz
      simp only [Params.dz₁]
      linarith
    · -- the second stage of immunity
      replace hpos : 0 < b₂ i * s.z₂ i := hpos
      have h1 : b₁ i * s.z₁ i ≤ b₂ i * s.z₂ i := hmax (Sum.inr (Sum.inl i))
      change b₂ i * P.dz₂ s i < 0
      have hz : 0 < s.z₂ i := pos_of_mul_pos_right hpos (hb₂ i).le
      refine mul_neg_of_pos_of_neg (hb₂ i) ?_
      have h2 : P.δ₁ i * s.z₁ i ≤ P.δ₂ i * s.z₂ i / 2 := by
        have h3 : b₂ i * s.z₂ i = b₁ i * (P.δ₂ i * s.z₂ i / (2 * P.δ₁ i)) := by
          simp only [b₂]; ring
        rw [h3] at h1
        refine (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h1 (hb₁ i)) (hδ₁ i).le).trans
          (le_of_eq ?_)
        have := (hδ₁ i).ne'
        field_simp
      have h4 := mul_pos (hδ₂ i) hz
      simp only [Params.dz₂]
      linarith
  · rintro (i | i | i)
    · simp [diseaseFree, State.y]
    · simp [diseaseFree, State.z₁]
    · simp [diseaseFree, State.z₂]
  · intro s hs h
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have h1 : s.y i / v i ≤ 0 := h (Sum.inl i)
      rw [div_le_iff₀ (hv i), zero_mul] at h1
      exact le_antisymm h1 (hs i).2.1
    · have h1 : b₁ i * s.z₁ i ≤ 0 := h (Sum.inr (Sum.inl i))
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hb₁ i)) (hs i).2.2.1
    · have h1 : b₂ i * s.z₂ i ≤ 0 := h (Sum.inr (Sum.inr i))
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hb₂ i)) (hs i).2.2.2

/-! ### Starts without infection -/

/-- **Without infection at time `0`** every solution converges to the disease-free state, also if
`1 < R0`. -/
theorem tendsto_of_not_infected (hP : P.Valid) {u : ℝ → State ι} (hu : Solves P.field u)
    (h0 : u 0 ∈ admissible ι) (hI : u 0 ∉ infected ι) : Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  have hK : IsCompact {s : State ι | s ∈ admissible ι ∧ ∀ i, s.y i = 0} := by
    have h1 : {s : State ι | s ∈ admissible ι ∧ ∀ i, s.y i = 0}
        = admissible ι ∩ ⋂ i, {s | s.y i = 0} := by ext; simp
    rw [h1]
    exact isCompact_admissible.inter_right (isClosed_iInter fun i =>
      isClosed_eq (State.continuous_y i) continuous_const)
  have hδ₁ := hP.δ₁_pos
  have hδ₂ := hP.δ₂_pos
  let b : ι → ℝ := fun i => P.δ₂ i / (2 * P.δ₁ i)
  have hb : ∀ i, 0 < b i := fun i => div_pos (hδ₂ i) (mul_pos two_pos (hδ₁ i))
  have hF := P.contDiff_field.continuous
  refine (extinction (F := P.field) (e := diseaseFree ι) hK (κ := ι ⊕ ι)
    (f := Sum.elim (fun i s => s.z₁ i) fun i s => b i * s.z₂ i)
    (d := Sum.elim (fun i s => P.dz₁ s i) fun i s => b i * P.dz₂ s i) ?_ ?_ ?_ ?_ ?_ ?_
    fun u hu h0 t ht => ⟨stays_admissible hP hu h0.1 ht, no_infection hP hu h0.1
      (fun ⟨i, hi⟩ => hi (h0.2 i)) ht⟩).2 u hu ⟨h0, no_infection hP hu h0 hI le_rfl⟩
  · rintro (i | i)
    · exact State.continuous_z₁ i
    · exact continuous_const.mul (State.continuous_z₂ i)
  · rintro (i | i)
    · exact (State.continuous_z₁ i).comp hF
    · exact continuous_const.mul ((State.continuous_z₂ i).comp hF)
  · rintro u hu (i | i) t ht
    · exact State.hasDerivWithinAt_z₁ (hu t ht) i
    · exact (State.hasDerivWithinAt_z₂ (hu t ht) i).const_mul _
  · rintro s hs (i | i) hpos hmax
    · replace hpos : 0 < s.z₁ i := hpos
      change P.dz₁ s i < 0
      have h1 := mul_pos (hδ₁ i) hpos
      simp only [Params.dz₁, hs.2 i, mul_zero, zero_sub]
      linarith
    · replace hpos : 0 < b i * s.z₂ i := hpos
      have h1 : s.z₁ i ≤ b i * s.z₂ i := hmax (Sum.inl i)
      change b i * P.dz₂ s i < 0
      have hz : 0 < s.z₂ i := pos_of_mul_pos_right hpos (hb i).le
      refine mul_neg_of_pos_of_neg (hb i) ?_
      have h2 := mul_le_mul_of_nonneg_left h1 (hδ₁ i).le
      have h3 : P.δ₁ i * (b i * s.z₂ i) = P.δ₂ i * s.z₂ i / 2 := by
        have := (hδ₁ i).ne'
        simp only [b]
        field_simp
      have h4 := mul_pos (hδ₂ i) hz
      simp only [Params.dz₂]
      linarith
  · rintro (i | i)
    · simp [diseaseFree, State.z₁]
    · simp [diseaseFree, State.z₂]
  · intro s hs h
    refine Prod.ext (funext fun i => hs.2 i) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact le_antisymm (h (Sum.inl i)) (hs.1 i).2.2.1
    · have h1 : b i * s.z₂ i ≤ 0 := h (Sum.inr i)
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hb i)) (hs.1 i).2.2.2

/-- If there is an equilibrium with infection, the disease-free state is not stable. -/
theorem not_stable_diseaseFree (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : ¬ StableIn P.field (admissible ι) (diseaseFree ι) := by
  obtain ⟨i₀, hi₀⟩ := id hI
  refine not_stableIn (e := e) (fun h => hi₀ (by rw [h]; rfl)) fun η hη => ?_
  -- the same small infected fraction `r` in every city
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη one_pos)
  let s : State ι := (fun _ => r, 0, 0)
  have hs : s ∈ admissible ι := fun i => by
    refine ⟨?_, hr0.le, le_rfl, le_rfl⟩
    have h1 : s.x i = 1 - r - 0 - 0 := rfl
    linarith [hr.trans_le (min_le_right _ _)]
  obtain ⟨u, hu0, hu, -⟩ := exists_unique_solution hP hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, (stable_and_tendsto hP he hI hF).2 u hu (hu0 ▸ hs)
    (hu0 ▸ ⟨i₀, hr0.ne'⟩)⟩
  rw [hu0, Prod.dist_eq]
  refine max_lt ((dist_pi_lt_iff hη).2 fun i => ?_) (by simpa [s, diseaseFree] using hη)
  simpa [s, diseaseFree, abs_of_pos hr0] using hr.trans_le (min_le_left _ _)

/-! ### The theorem -/

/-- **The full threshold behaviour**, for any finite set of cities and all valid rates. -/
theorem thresholdLaw [DecidableEq ι] (hP : P.Valid) :
    ThresholdLaw P.field (admissible ι) (infected ι) (diseaseFree ι) P.R0 := by
  refine ⟨fun s hs => exists_unique_solution hP hs, fun hR => ⟨fun e he hI hF => ?_,
    extinction_of_R0_le_one hP hR⟩, fun hR => ?_⟩
  · exact not_isEndemic hP.reduced (hP.R0_eq ▸ hR) _ (hP.isEndemic_reduced he hI hF)
  · obtain ⟨e, he, hI, hF⟩ := hP.exists_equilibrium hR
    obtain ⟨hstab, hconv⟩ := stable_and_tendsto hP he hI hF
    exact ⟨not_stable_diseaseFree hP he hI hF,
      fun u hu h0 h1 => tendsto_of_not_infected hP hu h0 h1,
      e, he, hI, hF, fun e' he' hI' hF' => tendsto_nhds_unique tendsto_const_nhds
        (hconv _ (solves_const hF') he' hI'), hstab, hconv⟩

/-- **The threshold theorem with two stages of immunity**, exactly as stated in
`SIRS/ImmuneStages/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdLaw hP

end SIRS.ImmuneStages

module

public import SIRS.LateWaning.Box
public import SIRS.Global.Weights

@[expose] public section

/-!
# The threshold theorem with two states of protection

`LateWaning.thresholdTheorem`: a proof of `LateWaning.ThresholdTheorem` as stated in
`SIRS/LateWaning/Statement.lean`.

For `1 < R0` the function `V` of `SIRS/LateWaning/LyapunovV.lean` decreases along every solution
with infection, from the time on when the solution has entered the region where `V` is defined.

For `R0 ≤ 1`: there are `v i > 0` that the infection does not enlarge. The largest of the numbers
`y i / v i`, `b₁ i * z₁ i` and `b₂ i * z₂ i` decreases, for suitable `b₁ i, b₂ i > 0`.
-/

open Set Filter Topology

namespace SIRS.LateWaning

open ImmuneStages (admissible infected fractions adm_eq mem_inner)
open ImmuneStages.State (sum_eq_one continuous_y continuous_z₁ continuous_z₂ hasDerivWithinAt_y
  hasDerivWithinAt_z₁ hasDerivWithinAt_z₂)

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

/-- **The endemic equilibrium** is stable and attracts every admissible solution with infection. -/
theorem stable_and_tendsto (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : StableIn P.field (admissible ι) e ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ infected ι →
        Tendsto u atTop (𝓝 e) := by
  have hin := inner_of_equilibrium hP he hI hF
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hI hin
  obtain ⟨h, k, hb⟩ := exists_Bounds hP hin
  have hk := hb.lt_x
  have hh := fun i => (hb.lt i).trans (hk i)
  have hmin : ∀ s ∈ region P e h k, s ≠ e → V P c e e < V P c e s := fun s hs hne => by
    rw [V_self hin]; exact V_pos hP hc0 hin hh hk hs hne
  have hneg := fun s (hs : s ∈ region P e h k) => Vdot_neg hP hc0 hF hc hin hh hk hs
  constructor
  · intro ε hε
    have hG := box_mem_nhds hin hb
    obtain ⟨η, hη, hstab⟩ := stable_of_antitone
      (mem_of_superset hG fun s hs => mem_region hs.1 hs.2) (continuousOn_V (c := c) hin hh hk)
        hmin hε
    obtain ⟨η', hη', hball⟩ := Metric.mem_nhds_iff.1 hG
    refine ⟨min η η', lt_min hη hη', fun u hu h0 hd => ?_⟩
    obtain ⟨h1, h2⟩ := hball (hd.trans_le (min_le_right _ _))
    have hI0 : u 0 ∈ infected ι := ⟨hI.choose, (mem_inner.1 h1 _).2.1.ne'⟩
    have hu' : ∀ t, 0 ≤ t → u t ∈ region P e h k := fun t ht => by
      refine mem_region ?_ (stays_box hP hF hb hu h0 le_rfl h2 ht)
      rcases ht.eq_or_lt with rfl | ht
      · exact h1
      · exact inner_of_infected hP hu h0 hI0 ht
    refine hstab u hu.continuousOn ?_ (hd.trans_le (min_le_left _ _))
    have hder := fun τ (hτ : 0 ≤ τ) =>
      hasDerivWithinAt_V (c := c) hu hin hh hk hτ (hu' τ hτ)
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun τ hτ => (hder τ hτ).continuousWithinAt)
      (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset)
      fun τ hτ => (hneg _ (hu' τ (interior_subset hτ))).1
  · intro u hu h0 h1
    obtain ⟨T, hT, hbox⟩ := eventually_box hP hF hb hu h0
    have ht : ∀ t, T + 1 ≤ t → 0 < t := fun t ht => by linarith
    have hu' : ∀ t, T + 1 ≤ t → u t ∈ region P e h k := fun t h2 =>
      mem_region (inner_of_infected hP hu h0 h1 (ht t h2)) (hbox t (by linarith))
    exact tendsto_of_strictLyapunov (t₀ := T + 1) (continuousOn_V (c := c) hin hh hk)
      (continuousOn_Vdot (c := c) hin hh hk) hmin
      (exists_compact_sublevel hP hc0 hin hh hk) (fun s hs => (hneg s hs).1)
      (fun s hs => (hneg s hs).2) hu' fun t h2 =>
        (hasDerivWithinAt_V hu hin hh hk (ht t h2).le (hu' t h2)).mono
          (Ici_subset_Ici.2 (by linarith))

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
  have h3 : s.x i ≤ 1 - s.y i := by linarith [sum_eq_one s i, (hs i).2.2.1, (hs i).2.2.2]
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos (hP.γ_pos i) hy).le
  have h5 := mul_pos (mul_pos (hP.γ_pos i) hy) hy
  simp only [Params.dy]
  linarith

/-- **Extinction if `R0 ≤ 1`**: the disease-free state is stable and attracts every admissible
solution. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    StableIn P.field (admissible ι) (ImmuneStages.diseaseFree ι) ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
        Tendsto u atTop (𝓝 (ImmuneStages.diseaseFree ι)) := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hP.reduced (hP.R0_eq ▸ hR)
  replace hvW : ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i := hvW
  have hγ := hP.γ_pos
  have hδ₁ := hP.δ₁_pos
  have hδ₂ := hP.δ₂_pos
  have hout := hP.out_pos
  let b₁ : ι → ℝ := fun i => (P.δ₁ i + P.ε i) / (2 * P.γ i * v i)
  have hb₁ : ∀ i, 0 < b₁ i := fun i => div_pos (hout i) (mul_pos (mul_pos two_pos (hγ i)) (hv i))
  let b₂ : ι → ℝ := fun i => b₁ i * P.δ₂ i / (2 * P.δ₁ i)
  have hb₂ : ∀ i, 0 < b₂ i := fun i => div_pos (mul_pos (hb₁ i) (hδ₂ i)) (mul_pos two_pos (hδ₁ i))
  have hF := P.contDiff_field.continuous
  have hdy : ∀ i, Continuous fun s => P.dy s i := fun i => (continuous_y i).comp hF
  have hdz₁ : ∀ i, Continuous fun s => P.dz₁ s i := fun i => (continuous_z₁ i).comp hF
  have hdz₂ : ∀ i, Continuous fun s => P.dz₂ s i := fun i => (continuous_z₂ i).comp hF
  refine extinction (κ := ι ⊕ ι ⊕ ι) (K := admissible ι)
    (f := Sum.elim (fun i s => s.y i / v i)
      (Sum.elim (fun i s => b₁ i * s.z₁ i) fun i s => b₂ i * s.z₂ i))
    (d := Sum.elim (fun i s => P.dy s i / v i)
      (Sum.elim (fun i s => b₁ i * P.dz₁ s i) fun i s => b₂ i * P.dz₂ s i))
    ImmuneStages.isCompact_admissible ?_ ?_ ?_ ?_ ?_ ?_ fun u hu h0 t ht => stays_admissible hP
      hu h0 ht
  · rintro (i | i | i)
    · exact (continuous_y i).div_const _
    · exact continuous_const.mul (continuous_z₁ i)
    · exact continuous_const.mul (continuous_z₂ i)
  · rintro (i | i | i)
    · exact (hdy i).div_const _
    · exact continuous_const.mul (hdz₁ i)
    · exact continuous_const.mul (hdz₂ i)
  · rintro u hu (i | i | i) t ht
    · exact (hasDerivWithinAt_y (hu t ht) i).div_const _
    · exact (hasDerivWithinAt_z₁ (hu t ht) i).const_mul _
    · exact (hasDerivWithinAt_z₂ (hu t ht) i).const_mul _
  · rintro s hs (i | i | i) hpos hmax
    · -- the infected fraction
      exact div_neg_of_neg_of_pos (dy_neg_of_max hP hv hvW hs hpos fun j => hmax (Sum.inl j)) (hv i)
    · -- the first state of protection
      replace hpos : 0 < b₁ i * s.z₁ i := hpos
      have h1 : s.y i / v i ≤ b₁ i * s.z₁ i := hmax (Sum.inl i)
      change b₁ i * P.dz₁ s i < 0
      have hz : 0 < s.z₁ i := pos_of_mul_pos_right hpos (hb₁ i).le
      refine mul_neg_of_pos_of_neg (hb₁ i) ?_
      have h2 : P.γ i * s.y i ≤ (P.δ₁ i + P.ε i) * s.z₁ i / 2 := by
        refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv i)).1 h1) (hγ i).le).trans
          (le_of_eq ?_)
        have := (hγ i).ne'
        have := (hv i).ne'
        simp only [b₁]
        field_simp
      have h4 := mul_pos (hout i) hz
      simp only [Params.dz₁]
      linarith
    · -- the second state of protection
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
    · simp [ImmuneStages.diseaseFree, ImmuneStages.State.y]
    · simp [ImmuneStages.diseaseFree, ImmuneStages.State.z₁]
    · simp [ImmuneStages.diseaseFree, ImmuneStages.State.z₂]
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
    (h0 : u 0 ∈ admissible ι) (hI : u 0 ∉ infected ι) : Tendsto u atTop (𝓝
      (ImmuneStages.diseaseFree ι)) := by
  have hK : IsCompact {s : State ι | s ∈ admissible ι ∧ ∀ i, s.y i = 0} := by
    have h1 : {s : State ι | s ∈ admissible ι ∧ ∀ i, s.y i = 0}
        = admissible ι ∩ ⋂ i, {s | s.y i = 0} := by ext; simp
    rw [h1]
    exact ImmuneStages.isCompact_admissible.inter_right (isClosed_iInter fun i =>
      isClosed_eq (continuous_y i) continuous_const)
  have hδ₁ := hP.δ₁_pos
  have hδ₂ := hP.δ₂_pos
  let b : ι → ℝ := fun i => P.δ₂ i / (2 * P.δ₁ i)
  have hb : ∀ i, 0 < b i := fun i => div_pos (hδ₂ i) (mul_pos two_pos (hδ₁ i))
  have hF := P.contDiff_field.continuous
  refine (extinction (F := P.field) (e := ImmuneStages.diseaseFree ι) hK (κ := ι ⊕ ι)
    (f := Sum.elim (fun i s => s.z₁ i) fun i s => b i * s.z₂ i)
    (d := Sum.elim (fun i s => P.dz₁ s i) fun i s => b i * P.dz₂ s i) ?_ ?_ ?_ ?_ ?_ ?_
    fun u hu h0 t ht => ⟨stays_admissible hP hu h0.1 ht, no_infection hP hu h0.1
      (fun ⟨i, hi⟩ => hi (h0.2 i)) ht⟩).2 u hu ⟨h0, no_infection hP hu h0 hI le_rfl⟩
  · rintro (i | i)
    · exact continuous_z₁ i
    · exact continuous_const.mul (continuous_z₂ i)
  · rintro (i | i)
    · exact (continuous_z₁ i).comp hF
    · exact continuous_const.mul ((continuous_z₂ i).comp hF)
  · rintro u hu (i | i) t ht
    · exact hasDerivWithinAt_z₁ (hu t ht) i
    · exact (hasDerivWithinAt_z₂ (hu t ht) i).const_mul _
  · rintro s hs (i | i) hpos hmax
    · replace hpos : 0 < s.z₁ i := hpos
      change P.dz₁ s i < 0
      have h1 := mul_pos (hP.out_pos i) hpos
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
    · simp [ImmuneStages.diseaseFree, ImmuneStages.State.z₁]
    · simp [ImmuneStages.diseaseFree, ImmuneStages.State.z₂]
  · intro s hs h
    refine Prod.ext (funext fun i => hs.2 i) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact le_antisymm (h (Sum.inl i)) (hs.1 i).2.2.1
    · have h1 : b i * s.z₂ i ≤ 0 := h (Sum.inr i)
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hb i)) (hs.1 i).2.2.2

/-- If there is an equilibrium with infection, the disease-free state is not stable. -/
theorem not_stable_diseaseFree (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : ¬ StableIn P.field (admissible ι) (ImmuneStages.diseaseFree ι) := by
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
  refine max_lt ((dist_pi_lt_iff hη).2 fun i => ?_) (by simpa [s, ImmuneStages.diseaseFree] using
    hη)
  simpa [s, ImmuneStages.diseaseFree, abs_of_pos hr0] using hr.trans_le (min_le_left _ _)

/-! ### The theorem -/

/-- **The full threshold behaviour**, for any finite set of cities and all valid rates. -/
theorem thresholdLaw [DecidableEq ι] (hP : P.Valid) :
    ThresholdLaw P.field (admissible ι) (infected ι) (ImmuneStages.diseaseFree ι) P.R0 := by
  refine ⟨fun s hs => exists_unique_solution hP hs, fun hR => ⟨fun e he hI hF => ?_,
    extinction_of_R0_le_one hP hR⟩, fun hR => ?_⟩
  · exact not_isEndemic hP.reduced (hP.R0_eq ▸ hR) _ (hP.isEndemic_reduced he hI hF)
  · obtain ⟨e, he, hI, hF⟩ := hP.exists_equilibrium hR
    obtain ⟨hstab, hconv⟩ := stable_and_tendsto hP he hI hF
    exact ⟨not_stable_diseaseFree hP he hI hF,
      fun u hu h0 h1 => tendsto_of_not_infected hP hu h0 h1,
      e, he, hI, hF, fun e' he' hI' hF' => tendsto_nhds_unique tendsto_const_nhds
        (hconv _ (solves_const hF') he' hI'), hstab, hconv⟩

/-- **The threshold theorem with two states of protection**, exactly as stated in
`SIRS/LateWaning/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdLaw hP

end SIRS.LateWaning

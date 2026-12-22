module

public import SIRS.Demography.LyapunovV
public import SIRS.Global.Weights

@[expose] public section

/-!
# The threshold theorem with births and deaths

`Demography.thresholdTheorem`: a proof of `Demography.ThresholdTheorem` as stated in
`SIRS/Demography/Statement.lean`. `Demography.exists_lyapunov_function`: the function `V` written
out.

For `R0 ≤ 1` the argument is as in `SIRS/Threshold/Extinction.lean`: with weights `v i > 0` that the
infection does not enlarge, the largest of the numbers `y i / v i` and `κ i * z i` decreases.
-/

open Set Filter Topology

namespace SIRS.Demography

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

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
  exact exists_balancing_weights (A := fun i j => e.x i * P.W i j * e.y j) hP.rates.irreducible
    (fun i j => mul_nonneg (mul_nonneg (he' i).1.le (hP.rates.irreducible.nonneg i j))
      (he' j).2.1.le)
    fun i j h => mul_pos (mul_pos (he' i).1 h) (he' j).2.1

/-- **The function `V`.** Let `e = (x*, y*, z*)` be an admissible equilibrium with infection. There
are `c i > 0` such that the matrix `c i * x* i * W i j * y* j` has equal row and column sums, and
for all such `c` the function

  `V = ∑ i, ( c i * [ (x i - x* i - x* i * log (x i / x* i)) + (y i - y* i - y* i * log (y i / y* i)) ]
      + c i * δ i * y* i / (δ i + μ i) * (z i - z* i - z* i * log (z i / z* i)) )`

has the following properties on the states with positive `x i`, `y i`, `z i` in every city:
`V ≥ 0`, and `V = 0` only at `e`; the derivative `V'` of `V` along the model is `≤ 0`, and `V' = 0`
only at `e`. Every admissible solution with infection at time `0` consists of such states for
`t > 0`. An explicit formula for `V'` is `Demography.Vdot_eq`. -/
theorem exists_lyapunov_function (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i)) ∧
    ∀ c : ι → ℝ, (∀ i, 0 < c i) →
      (∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i)) →
      ∃ V V' : State ι → ℝ,
        (∀ s, V s = ∑ i, (c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
            + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i)))
          + c i * P.δ i * e.y i / (P.δ i + P.μ i)
            * (s.z i - e.z i - e.z i * Real.log (s.z i / e.z i)))) ∧
        (∀ s : State ι, (∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i) →
          0 ≤ V s ∧ (V s = 0 ↔ s = e) ∧ V' s ≤ 0 ∧ (V' s = 0 ↔ s = e)) ∧
        ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ infected ι → ∀ t, 0 < t →
          (∀ i, 0 < (u t).x i ∧ 0 < (u t).y i ∧ 0 < (u t).z i) ∧
          HasDerivAt (fun τ => V (u τ)) (V' (u t)) t := by
  have hin := inner_of_equilibrium hP he hI hF
  refine ⟨exists_weights hP hI hin, fun c hc0 hc => ⟨(fractions ι).V (weight P c e) e,
    (fractions ι).Vdot P.field (weight P c e) e, V_eq P c e, fun s hs => ?_,
    fun u hu h0 hI t ht => ?_⟩⟩
  · have hs' := mem_inner.2 hs
    rcases eq_or_ne s e with rfl | hne
    · simp [Fractions.V_self hs', Fractions.Vdot_self hs']
    · have h1 := Fractions.V_pos (weight_pos hP hc0 hin) hin hs' hne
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
      (fractions ι).Vdot P.field (weight P c e) e s < 0 := fun s hs hne =>
    Vdot_neg hP hc0 hF hc hin hs hne
  refine ⟨Fractions.stableIn (weight_pos hP hc0 hin) hin hneg fun u hu h0 h1 t ht => ?_,
    fun u hu h0 h1 => Fractions.tendsto P.contDiff_field.continuous (weight_pos hP hc0 hin) hin hneg
      hu fun t ht => inner_of_infected hP hu h0 h1 ht⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact h1
  · obtain ⟨i, -⟩ := hI
    exact inner_of_infected hP hu h0 ⟨i, (mem_inner.1 h1 i).2.1.ne'⟩ ht

/-- **Extinction if `R0 ≤ 1`**: the disease-free state is stable and attracts every admissible
solution. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    StableIn P.field (admissible ι) (diseaseFree ι) ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
        Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hP.reduced (hP.R0_eq ▸ hR)
  replace hvW : ∀ i, ∑ j, P.W i j * v j ≤ (P.γ i + P.μ i) * v i := hvW
  have hγ := hP.rates.γ_pos
  -- the factor of `z i`
  let κ : ι → ℝ := fun i => (P.δ i + P.μ i) / (2 * P.γ i * v i)
  have hκ : ∀ i, 0 < κ i := fun i => div_pos (hP.δμ_pos i) (mul_pos (mul_pos two_pos (hγ i)) (hv i))
  have hdy : Continuous P.dy := continuous_fst.comp P.contDiff_field.continuous
  have hdz : Continuous P.dz := continuous_snd.comp P.contDiff_field.continuous
  refine extinction (κ := ι ⊕ ι) (K := admissible ι)
    (f := Sum.elim (fun i s => s.y i / v i) fun i s => κ i * s.z i)
    (d := Sum.elim (fun i s => P.dy s i / v i) fun i s => κ i * P.dz s i)
    (adm_eq (ι := ι) ▸ (fractions ι).compact) ?_ ?_ ?_ ?_ ?_ ?_
    fun u hu h0 t ht => stays_admissible hP hu h0 ht
  · rintro (i | i)
    · exact (State.continuous_y i).div_const _
    · exact continuous_const.mul (State.continuous_z i)
  · rintro (i | i)
    · exact ((continuous_apply i).comp hdy).div_const _
    · exact continuous_const.mul ((continuous_apply i).comp hdz)
  · rintro u hu (i | i) t ht
    · exact (State.hasDerivWithinAt_y (hu t ht) i).div_const _
    · exact (State.hasDerivWithinAt_z (hu t ht) i).const_mul _
  · rintro s hs (i | i) hpos hmax
    · -- the infection decreases where `y i / v i` is largest
      replace hpos : 0 < s.y i / v i := hpos
      replace hmax : ∀ j, s.y j / v j ≤ s.y i / v i := fun j => hmax (Sum.inl j)
      change P.dy s i / v i < 0
      have hyi : 0 < s.y i := (div_pos_iff_of_pos_right (hv i)).1 hpos
      have h1 : ∑ j, P.W i j * s.y j ≤ (P.γ i + P.μ i) * s.y i := by
        calc ∑ j, P.W i j * s.y j ≤ ∑ j, s.y i / v i * (P.W i j * v j) :=
              Finset.sum_le_sum fun j _ => by
                have := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv j)).1 (hmax j))
                  (hP.rates.irreducible.nonneg i j)
                linarith
          _ = s.y i / v i * ∑ j, P.W i j * v j := (Finset.mul_sum _ _ _).symm
          _ ≤ s.y i / v i * ((P.γ i + P.μ i) * v i) := mul_le_mul_of_nonneg_left (hvW i) hpos.le
          _ = _ := by have := (hv i).ne'; field_simp
      have h2 := mul_le_mul_of_nonneg_left h1 (hs i).1
      have h3 : s.x i < 1 := by linarith [s.x_add_y_add_z i, (hs i).2.2]
      have h4 := mul_lt_mul_of_pos_right h3 (mul_pos (hP.γμ_pos i) hyi)
      refine div_neg_of_neg_of_pos ?_ (hv i)
      simp only [Params.dy]
      linarith
    · replace hpos : 0 < κ i * s.z i := hpos
      have h1 : s.y i / v i ≤ κ i * s.z i := hmax (Sum.inl i)
      change κ i * P.dz s i < 0
      have hz : 0 < s.z i := pos_of_mul_pos_right hpos (hκ i).le
      refine mul_neg_of_pos_of_neg (hκ i) ?_
      have h2 : P.γ i * s.y i ≤ (P.δ i + P.μ i) * s.z i / 2 := by
        have h3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv i)).1 h1) (hγ i).le
        refine h3.trans (le_of_eq ?_)
        have := (hγ i).ne'
        have := (hv i).ne'
        simp only [κ]
        field_simp
      have h4 := mul_pos (hP.δμ_pos i) hz
      simp only [Params.dz]
      linarith
  · rintro (i | i)
    · simp [diseaseFree, State.y]
    · simp [diseaseFree, State.z]
  · intro s hs h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h1 : s.y i / v i ≤ 0 := h (Sum.inl i)
      rw [div_le_iff₀ (hv i), zero_mul] at h1
      exact le_antisymm h1 (hs i).2.1
    · have h1 : κ i * s.z i ≤ 0 := h (Sum.inr i)
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hκ i)) (hs i).2.2

/-- **Without infection at time `0`** every solution converges to the disease-free state, also if
`1 < R0`. -/
theorem tendsto_of_not_infected (hP : P.Valid) {u : ℝ → State ι} (hu : Solves P.field u)
    (h0 : u 0 ∈ admissible ι) (hI : u 0 ∉ infected ι) : Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  have hnot : ∀ s : State ι, s ∉ infected ι → ∀ i, s.y i = 0 := fun s h i =>
    by_contra fun hi => h ⟨i, hi⟩
  have hK : IsCompact {s : State ι | s ∈ admissible ι ∧ ∀ i, s.y i = 0} := by
    have h1 : {s : State ι | s ∈ admissible ι ∧ ∀ i, s.y i = 0}
        = (fractions ι).adm ∩ ⋂ i, {s | s.y i = 0} := by ext; simp [adm_eq]
    rw [h1]
    exact (fractions ι).compact.inter_right
      (isClosed_iInter fun i => isClosed_eq (State.continuous_y i) continuous_const)
  refine (extinction (F := P.field) (e := diseaseFree ι) hK
    (f := fun i s => s.z i) (d := fun i s => P.dz s i)
    State.continuous_z
    (fun i => (continuous_apply i).comp (continuous_snd.comp P.contDiff_field.continuous))
    (fun u hu i t ht => State.hasDerivWithinAt_z (hu t ht) i) (fun s hs i hpos _ => ?_)
    (fun i => le_rfl) (fun s hs h => Prod.ext (funext hs.2)
      (funext fun i => le_antisymm (h i) (hs.1 i).2.2))
    fun u hu h0 t ht => ⟨stays_admissible hP hu h0.1 ht, no_infection hP hu h0.1
      (fun ⟨i, hi⟩ => hi (h0.2 i)) ht⟩).2 u hu ⟨h0, hnot _ hI⟩
  have h1 := mul_pos (hP.δμ_pos i) hpos
  simp only [Params.dz, hs.2 i, mul_zero, zero_sub]
  linarith

/-- If there is an equilibrium with infection, the disease-free state is not stable. -/
theorem not_stable_diseaseFree (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : ¬ StableIn P.field (admissible ι) (diseaseFree ι) := by
  obtain ⟨i₀, hi₀⟩ := id hI
  refine not_stableIn (e := e) (fun h => hi₀ (by rw [h]; rfl)) fun η hη => ?_
  -- the same small infected fraction `a` in every city
  obtain ⟨a, ha0, ha⟩ := exists_between (lt_min hη one_pos)
  let s : State ι := (fun _ => a, 0)
  have hs : s ∈ admissible ι := fun i => by
    refine ⟨?_, ha0.le, le_rfl⟩
    have h1 : s.x i = 1 - a - 0 := rfl
    linarith [ha.trans_le (min_le_right _ _)]
  obtain ⟨u, hu0, hu, -⟩ := exists_unique_solution hP hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, (stable_and_tendsto hP he hI hF).2 u hu (hu0 ▸ hs)
    (hu0 ▸ ⟨i₀, ha0.ne'⟩)⟩
  rw [hu0, Prod.dist_eq]
  refine max_lt ((dist_pi_lt_iff hη).2 fun i => ?_) (by simpa [s, diseaseFree] using hη)
  simpa [s, diseaseFree, abs_of_pos ha0] using ha.trans_le (min_le_left _ _)

/-- **The full threshold behaviour**, for any finite set of cities and all valid rates. -/
theorem thresholdLaw [DecidableEq ι] (hP : P.Valid) :
    ThresholdLaw P.field (admissible ι) (infected ι) (diseaseFree ι) P.R0 := by
  refine ⟨fun s hs => exists_unique_solution hP hs, fun hR => ⟨fun e he hI hF => ?_,
    extinction_of_R0_le_one hP hR⟩, fun hR => ?_⟩
  · exact not_isEndemic hP.reduced (hP.R0_eq ▸ hR) e (hP.isEndemic_iff.2 ⟨he, hI, hF⟩)
  · obtain ⟨e, he⟩ := exists_isEndemic hP.reduced (hP.R0_eq ▸ hR)
    obtain ⟨he, hI, hF⟩ := hP.isEndemic_iff.1 he
    obtain ⟨hstab, hconv⟩ := stable_and_tendsto hP he hI hF
    exact ⟨not_stable_diseaseFree hP he hI hF,
      fun u hu h0 h1 => tendsto_of_not_infected hP hu h0 h1,
      e, he, hI, hF, fun e' he' hI' hF' => tendsto_nhds_unique tendsto_const_nhds
        (hconv _ (solves_const hF') he' hI'), hstab, hconv⟩

/-- **The threshold theorem with births and deaths**, exactly as stated in
`SIRS/Demography/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdLaw hP

end SIRS.Demography

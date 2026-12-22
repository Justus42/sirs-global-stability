module

public import SIRS.Latency.LyapunovV
public import SIRS.Global.Weights

@[expose] public section

/-!
# The threshold theorem with a latent period, births and deaths

`Latency.thresholdTheorem`: a proof of `Latency.ThresholdTheorem` as stated in
`SIRS/Latency/Statement.lean`. `Latency.exists_lyapunov_function`: the function `V` written out.

For `R0 ≤ 1`: there are `v i > 0` that the infection does not enlarge. With
`w i = (γ i + μ i) v i / α i` the largest of the numbers `a i * (1 + a i) / w i`, `y i / v i` and
`κ i * z i` decreases. The factor `1 + a i` is needed at `R0 = 1`: with `a i / w i` instead, the
largest number could stand still. -/

open Set Filter Topology

namespace SIRS.Latency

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
  exact exists_balancing_weights (A := fun i j => e.x i * P.W i j * e.y j) hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (he' i).1.le (hP.W_nonneg i j)) (he' j).2.2.1.le)
    fun i j h => mul_pos (mul_pos (he' i).1 h) (he' j).2.2.1

/-- **The function `V`.** Let `e = (x*, a*, y*, z*)` be an admissible equilibrium with infection.
There are `c i > 0` such that the matrix `c i * x* i * W i j * y* j` has equal row and column sums,
and for all such `c` the function

  `V = ∑ i, c i * ( (x i - x* i - x* i * log (x i / x* i)) + (a i - a* i - a* i * log (a i / a* i))`
      `+ (α i + μ i + δ i * z* i) / α i * (y i - y* i - y* i * log (y i / y* i))`
      `+ δ i * (a* i + y* i) / (δ i + μ i) * (z i - z* i - z* i * log (z i / z* i)) )`

has the following properties on the states with positive fractions in every city: `V ≥ 0`, and
`V = 0` only at `e`; the derivative `V'` of `V` along the model is `≤ 0`, and `V' = 0` only at `e`.
Every admissible solution with infection at time `0` consists of such states for `t > 0`. An
explicit formula for `V'` is `Latency.Vdot_eq`. -/
theorem exists_lyapunov_function (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i)) ∧
    ∀ c : ι → ℝ, (∀ i, 0 < c i) →
      (∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i)) →
      ∃ V V' : State ι → ℝ,
        (∀ s, V s = ∑ i, c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
          + (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i))
          + (P.α i + P.μ i + P.δ i * e.z i) / P.α i
            * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
          + P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i)
            * (s.z i - e.z i - e.z i * Real.log (s.z i / e.z i)))) ∧
        (∀ s : State ι, (∀ i, 0 < s.x i ∧ 0 < s.a i ∧ 0 < s.y i ∧ 0 < s.z i) →
          0 ≤ V s ∧ (V s = 0 ↔ s = e) ∧ V' s ≤ 0 ∧ (V' s = 0 ↔ s = e)) ∧
        ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ infected ι → ∀ t, 0 < t →
          (∀ i, 0 < (u t).x i ∧ 0 < (u t).a i ∧ 0 < (u t).y i ∧ 0 < (u t).z i) ∧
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
    exact inner_of_infected hP hu h0 ⟨i, Or.inl (mem_inner.1 h1 i).2.1.ne'⟩ ht

/-- **Extinction if `R0 ≤ 1`**: the disease-free state is stable and attracts every admissible
solution. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    StableIn P.field (admissible ι) (diseaseFree ι) ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
        Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hP.reduced (hP.R0_eq ▸ hR)
  replace hvW : ∀ i, ∑ j, P.W i j * v j ≤ P.g i * v i := hvW
  have hγ := hP.γ_pos
  have hα := hP.α_pos
  let w : ι → ℝ := fun i => (P.γ i + P.μ i) * v i / P.α i
  have hw : ∀ i, 0 < w i := fun i => div_pos (mul_pos (hP.γμ_pos i) (hv i)) (hα i)
  have hgw : ∀ i, P.g i * v i = (P.α i + P.μ i) * w i := fun i => by
    simp only [Params.g, w]; ring
  have hαw : ∀ i, P.α i * w i = (P.γ i + P.μ i) * v i := fun i => mul_div_cancel₀ _ (hα i).ne'
  let κ : ι → ℝ := fun i => (P.δ i + P.μ i) / (2 * P.γ i * v i)
  have hκ : ∀ i, 0 < κ i := fun i => div_pos (hP.δμ_pos i) (mul_pos (mul_pos two_pos (hγ i)) (hv i))
  have hF := P.contDiff_field.continuous
  have hda : ∀ i, Continuous fun s => P.da s i := fun i => (State.continuous_a i).comp hF
  have hdy : ∀ i, Continuous fun s => P.dy s i := fun i => (State.continuous_y i).comp hF
  have hdz : ∀ i, Continuous fun s => P.dz s i := fun i => (State.continuous_z i).comp hF
  refine extinction (κ := ι ⊕ ι ⊕ ι) (K := admissible ι)
    (f := Sum.elim (fun i s => s.a i * (1 + s.a i) / w i)
      (Sum.elim (fun i s => s.y i / v i) fun i s => κ i * s.z i))
    (d := Sum.elim (fun i s => (P.da s i * (1 + s.a i) + s.a i * P.da s i) / w i)
      (Sum.elim (fun i s => P.dy s i / v i) fun i s => κ i * P.dz s i))
    isCompact_admissible ?_ ?_ ?_ ?_ ?_ ?_ fun u hu h0 t ht => stays_admissible hP hu h0 ht
  · rintro (i | i | i)
    · exact ((State.continuous_a i).mul
        (continuous_const.add (State.continuous_a i))).div_const _
    · exact (State.continuous_y i).div_const _
    · exact continuous_const.mul (State.continuous_z i)
  · rintro (i | i | i)
    · exact (((hda i).mul (continuous_const.add (State.continuous_a i))).add
        ((State.continuous_a i).mul (hda i))).div_const _
    · exact (hdy i).div_const _
    · exact continuous_const.mul (hdz i)
  · rintro u hu (i | i | i) t ht
    · have h1 := State.hasDerivWithinAt_a (hu t ht) i
      exact (h1.mul (h1.const_add 1)).div_const _
    · exact (State.hasDerivWithinAt_y (hu t ht) i).div_const _
    · exact (State.hasDerivWithinAt_z (hu t ht) i).const_mul _
  · rintro s hs (i | i | i) hpos hmax
    · -- the latent fraction
      replace hpos : 0 < s.a i * (1 + s.a i) / w i := hpos
      replace hmax : ∀ j, s.y j / v j ≤ s.a i * (1 + s.a i) / w i := fun j =>
        hmax (Sum.inr (Sum.inl j))
      change (P.da s i * (1 + s.a i) + s.a i * P.da s i) / w i < 0
      have h0 := (hs i).2.1
      have ha : 0 < s.a i := h0.lt_of_ne' fun h => by simp [h] at hpos
      have h1 : ∑ j, P.W i j * s.y j ≤ (P.α i + P.μ i) * (s.a i * (1 + s.a i)) := by
        calc ∑ j, P.W i j * s.y j ≤ ∑ j, s.a i * (1 + s.a i) / w i * (P.W i j * v j) :=
              Finset.sum_le_sum fun j _ => by
                have := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv j)).1 (hmax j))
                  (hP.W_nonneg i j)
                linarith
          _ = s.a i * (1 + s.a i) / w i * ∑ j, P.W i j * v j := (Finset.mul_sum _ _ _).symm
          _ ≤ s.a i * (1 + s.a i) / w i * ((P.α i + P.μ i) * w i) :=
              mul_le_mul_of_nonneg_left (hgw i ▸ hvW i) hpos.le
          _ = _ := by have := (hw i).ne'; field_simp
      have h2 := mul_le_mul_of_nonneg_left h1 (hs i).1
      have h3 : s.x i ≤ 1 - s.a i := by linarith [s.sum_eq_one i, (hs i).2.2.1, (hs i).2.2.2]
      have h4 := mul_le_mul_of_nonneg_right h3
        (mul_nonneg (hP.αμ_pos i).le (mul_nonneg h0 (by linarith : 0 ≤ 1 + s.a i)))
      have h5 := mul_pos (hP.αμ_pos i) (pow_pos ha 3)
      have h6 : P.da s i < 0 := by
        simp only [Params.da]
        linarith
      have h7 := mul_neg_of_neg_of_pos h6 (by linarith : 0 < 1 + s.a i)
      have h8 := mul_neg_of_pos_of_neg ha h6
      exact div_neg_of_neg_of_pos (by linarith) (hw i)
    · -- the infectious fraction
      replace hpos : 0 < s.y i / v i := hpos
      have h1 : s.a i * (1 + s.a i) / w i ≤ s.y i / v i := hmax (Sum.inl i)
      change P.dy s i / v i < 0
      have hy : 0 < s.y i := (div_pos_iff_of_pos_right (hv i)).1 hpos
      have h2 : P.α i * (s.a i * (1 + s.a i)) ≤ (P.γ i + P.μ i) * s.y i := by
        have h3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hw i)).1 h1) (hα i).le
        refine h3.trans (le_of_eq ?_)
        have := (hv i).ne'
        calc P.α i * (s.y i / v i * w i) = s.y i / v i * (P.α i * w i) := by ring
          _ = _ := by rw [hαw]; field_simp
      refine div_neg_of_neg_of_pos ?_ (hv i)
      simp only [Params.dy]
      rcases (hs i).2.1.eq_or_lt with h0 | h0
      · have := mul_pos (hP.γμ_pos i) hy
        rw [← h0]
        linarith
      · have := mul_pos (hα i) (pow_pos h0 2)
        linarith
    · -- the immune fraction
      replace hpos : 0 < κ i * s.z i := hpos
      have h1 : s.y i / v i ≤ κ i * s.z i := hmax (Sum.inr (Sum.inl i))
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
  · rintro (i | i | i)
    · simp [diseaseFree, State.a]
    · simp [diseaseFree, State.y]
    · simp [diseaseFree, State.z]
  · intro s hs h
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have h1 : s.a i * (1 + s.a i) / w i ≤ 0 := h (Sum.inl i)
      rw [div_le_iff₀ (hw i), zero_mul] at h1
      have h0 := (hs i).2.1
      exact le_antisymm (nonpos_of_mul_nonpos_left h1 (by linarith)) h0
    · have h1 : s.y i / v i ≤ 0 := h (Sum.inr (Sum.inl i))
      rw [div_le_iff₀ (hv i), zero_mul] at h1
      exact le_antisymm h1 (hs i).2.2.1
    · have h1 : κ i * s.z i ≤ 0 := h (Sum.inr (Sum.inr i))
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hκ i)) (hs i).2.2.2

/-- **Without infection at time `0`** every solution converges to the disease-free state, also if
`1 < R0`. -/
theorem tendsto_of_not_infected (hP : P.Valid) {u : ℝ → State ι} (hu : Solves P.field u)
    (h0 : u 0 ∈ admissible ι) (hI : u 0 ∉ infected ι) : Tendsto u atTop (𝓝 (diseaseFree ι)) := by
  have hK : IsCompact {s : State ι | s ∈ admissible ι ∧ ∀ i, s.a i = 0 ∧ s.y i = 0} := by
    have h1 : {s : State ι | s ∈ admissible ι ∧ ∀ i, s.a i = 0 ∧ s.y i = 0}
        = admissible ι ∩ ⋂ i, ({s | s.a i = 0} ∩ {s | s.y i = 0}) := by ext; simp
    rw [h1]
    exact isCompact_admissible.inter_right (isClosed_iInter fun i =>
      (isClosed_eq (State.continuous_a i) continuous_const).inter
        (isClosed_eq (State.continuous_y i) continuous_const))
  refine (extinction (F := P.field) (e := diseaseFree ι) hK (f := fun i s => s.z i)
    (d := fun i s => P.dz s i) State.continuous_z
    (fun i => (State.continuous_z i).comp P.contDiff_field.continuous)
    (fun u hu i t ht => State.hasDerivWithinAt_z (hu t ht) i) (fun s hs i hpos _ => ?_)
    (fun i => le_rfl) (fun s hs h => Prod.ext (funext fun i => (hs.2 i).1)
      (Prod.ext (funext fun i => (hs.2 i).2)
        (funext fun i => le_antisymm (h i) (hs.1 i).2.2.2)))
    fun u hu h0 t ht => ⟨stays_admissible hP hu h0.1 ht, no_infection hP hu h0.1
      (fun ⟨i, hi⟩ => hi.elim (fun h => h (h0.2 i).1) fun h => h (h0.2 i).2) ht⟩).2 u hu
    ⟨h0, no_infection hP hu h0 hI le_rfl⟩
  have h1 := mul_pos (hP.δμ_pos i) hpos
  simp only [Params.dz, (hs.2 i).2, mul_zero, zero_sub]
  linarith

/-- If there is an equilibrium with infection, the disease-free state is not stable. -/
theorem not_stable_diseaseFree (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : ¬ StableIn P.field (admissible ι) (diseaseFree ι) := by
  obtain ⟨i₀, hi₀⟩ := id hI
  refine not_stableIn (e := e) (fun h => ?_) fun η hη => ?_
  · rw [h] at hi₀
    exact hi₀.elim (fun h => h rfl) fun h => h rfl
  -- the same small latent fraction `r` in every city
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη one_pos)
  let s : State ι := (fun _ => r, 0, 0)
  have hs : s ∈ admissible ι := fun i => by
    refine ⟨?_, hr0.le, le_rfl, le_rfl⟩
    have h1 : s.x i = 1 - r - 0 - 0 := rfl
    linarith [hr.trans_le (min_le_right _ _)]
  obtain ⟨u, hu0, hu, -⟩ := exists_unique_solution hP hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, (stable_and_tendsto hP he hI hF).2 u hu (hu0 ▸ hs)
    (hu0 ▸ ⟨i₀, Or.inl hr0.ne'⟩)⟩
  rw [hu0, Prod.dist_eq]
  refine max_lt ((dist_pi_lt_iff hη).2 fun i => ?_) (by simpa [s, diseaseFree] using hη)
  simpa [s, diseaseFree, abs_of_pos hr0] using hr.trans_le (min_le_left _ _)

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

/-- **The threshold theorem with a latent period**, exactly as stated in
`SIRS/Latency/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdLaw hP

end SIRS.Latency

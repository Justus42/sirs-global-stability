module

public import SIRS.TwoVariants.AloneResidual
public import SIRS.TwoVariants.Main
public import SIRS.TwoVariants.PersistenceStatement

@[expose] public section

/-!
# Two variants: both persist if each can invade the other

* `persists₁`: if variant 2 alone settles at `e₂` and variant 1 can invade `e₂`, then variant 1
  persists in every admissible solution in which it is present at the start;
* `bothPersist`: if each variant can invade the equilibrium of the other one, both persist in all
  cities;
* `persistenceTheorem` proves `PersistenceStatement`, `threeCityPersistence` proves
  `ThreeCityPersistence`, both from `SIRS/TwoVariants/PersistenceStatement.lean`.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

variable {ι : Type*} [Fintype ι] {P : Params ι}

/-- **Variant 1 persists** if it can invade the equilibrium of variant 2. The lower bound for the
total number of its infections does not depend on the start. -/
theorem persists₁ [DecidableEq ι] (hP : P.Nonneg) (hV : P.single₁.Valid) (hR : 1 < P.single₁.R0)
    {e₂ : State ι} (h₂ : P.SettlesAlone₂ e₂) (hinv : P.Invades₁ e₂) :
    ∃ η > 0, ∀ z : ℝ → State ι, Solves P.field z → z 0 ∈ admissible ι → (z 0).u ≠ 0 →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → η ≤ ∑ i, (z t).u i := by
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_semiflow (F := P.field) P.contDiff_field.locallyLipschitz
    (isCompact_admissible (ι := ι)) fun s hs => by
      obtain ⟨z, hz0, hz, hadm, -⟩ := exists_unique_solution hP hs
      exact ⟨z, hz0, hz, hadm⟩
  obtain ⟨η, hη, h1⟩ := persists_of_boundary hP isCompact_admissible Subset.rfl Φ hΦ fun s hs hu => by
    have h0 : Φ.φ 0 s = s := Φ.zero s hs
    by_cases hv : s.v = 0
    · exact ⟨0, invades₁_free hP hV hR,
        tendsto_free hP (hΦ s hs) (h0.symm ▸ hs) (h0.symm ▸ hu) (h0.symm ▸ hv)⟩
    · exact ⟨e₂, hinv,
        h₂.tendsto _ (hΦ s hs) (h0.symm ▸ hs) (h0.symm ▸ hv) (h0.symm ▸ hu)⟩
  refine ⟨η, hη, fun z hz h0 hu => ?_⟩
  obtain ⟨T, hT, h2⟩ := h1 _ h0 hu
  exact ⟨T, hT, fun t ht => by rw [hΦu z hz h0 t (hT.trans ht)]; exact h2 t ht⟩

/-- **Both variants persist in all cities** if each can invade the equilibrium of the other one. -/
theorem bothPersist [DecidableEq ι] (h₁ : P.single₁.Valid) (h₂ : P.single₂.Valid)
    (hR₁ : 1 < P.single₁.R0) (hR₂ : 1 < P.single₂.R0) {e₁ e₂ : State ι} (he₁ : P.SettlesAlone₁ e₁)
    (he₂ : P.SettlesAlone₂ e₂) (hinv₂ : P.Invades₂ e₁) (hinv₁ : P.Invades₁ e₂) : P.BothPersist := by
  have hP := nonneg_of_valid h₁ h₂
  obtain ⟨η₁, hη₁, hu⟩ := persists₁ hP h₁ hR₁ he₂ hinv₁
  -- variant 2: exchange the variants
  obtain ⟨η₂, hη₂, hv⟩ := persists₁ (P := P.swap) hP.swap h₂ hR₂
    (settlesAlone_swap (P := P.swap) (e := e₁.swap) he₁)
    (invades_swap (P := P.swap) (e := e₁.swap) hinv₂)
  -- one time unit later the fractions in all cities are positive, and a compact set gives a bound
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_semiflow (F := P.field) P.contDiff_field.locallyLipschitz
    (isCompact_admissible (ι := ι)) fun s hs => by
      obtain ⟨z, hz0, hz, hadm, -⟩ := exists_unique_solution hP hs
      exact ⟨z, hz0, hz, hadm⟩
  let K : Set (State ι) := admissible ι ∩ ({s | η₁ ≤ ∑ i, s.u i} ∩ {s | η₂ ≤ ∑ i, s.v i})
  have hK : IsCompact K := isCompact_admissible.inter_right
    ((isClosed_le continuous_const (continuous_finsetSum _ fun i _ => State.continuous_u i)).inter
      (isClosed_le continuous_const (continuous_finsetSum _ fun i _ => State.continuous_v i)))
  have hpos : ∀ s ∈ K, ∀ k, 0 < (fractions ι).q k (Φ.φ 1 s) := fun s hs => by
    have h0 : Φ.φ 0 s = s := Φ.zero s hs.1
    have hsu : s.u ≠ 0 := fun h => by
      have h1 : η₁ ≤ ∑ i, s.u i := hs.2.1
      simp only [h, Pi.zero_apply, Finset.sum_const_zero] at h1
      exact h1.not_gt hη₁
    have hsv : s.v ≠ 0 := fun h => by
      have h1 : η₂ ≤ ∑ i, s.v i := hs.2.2
      simp only [h, Pi.zero_apply, Finset.sum_const_zero] at h1
      exact h1.not_gt hη₂
    have hz := hΦ s hs.1
    have hz0 : Φ.φ 0 s ∈ admissible ι := h0.symm ▸ hs.1
    have hu0 : (Φ.φ 0 s).u ≠ 0 := h0.symm ▸ hsu
    have hv0 : (Φ.φ 0 s).v ≠ 0 := h0.symm ▸ hsv
    rintro ⟨i, l⟩
    fin_cases l
    · exact x_pos hP hz hz0 one_pos i
    · exact u_pos hP hz hz0 h₁.irreducible hu0 one_pos i
    · exact u_pos hP.swap (solves_swap hz) (State.swap_mem_admissible hz0) h₂.irreducible hv0
        one_pos i
    · exact p_pos hP hz hz0 h₁.irreducible hu0 one_pos i
    · exact p_pos hP.swap (solves_swap hz) (State.swap_mem_admissible hz0) h₂.irreducible hv0
        one_pos i
  have hbound : ∀ k, ∃ η > 0, ∀ s ∈ K, η ≤ (fractions ι).q k (Φ.φ 1 s) := fun k => by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun s hs => by simp [h] at hs⟩
    · have hc : ContinuousOn (fun s => (fractions ι).q k (Φ.φ 1 s)) K := by
        refine ((fractions ι).smooth k).continuous.comp_continuousOn
          (Metric.continuousOn_iff.2 fun s hs ε hε => ?_)
        obtain ⟨r, hr, h1⟩ := Φ.exists_nhds hs.1 zero_le_one hε
        exact ⟨r, hr, fun s' hs' hd => h1 s' hs'.1 hd 1 zero_le_one le_rfl⟩
      obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn h hc
      exact ⟨_, hpos m hm k, fun s hs => hmin hs⟩
  choose η hη hle using hbound
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ η₀ > 0, ∀ k, η₀ ≤ η k := by
    rcases isEmpty_or_nonempty (ι × Fin 5) with h | h
    · exact ⟨1, one_pos, fun k => h.elim k⟩
    · obtain ⟨k, hk⟩ := Finite.exists_min η
      exact ⟨η k, hη k, hk⟩
  refine ⟨η₀, hη₀, fun z hz h0 hu0 hv0 => ?_⟩
  obtain ⟨T₁, hT₁, h1⟩ := hu z hz h0 hu0
  obtain ⟨T₂, hT₂, h2⟩ := hv _ (solves_swap hz) (State.swap_mem_admissible h0) hv0
  refine ⟨max T₁ T₂ + 1, by linarith [le_max_left T₁ T₂], fun t ht i => ?_⟩
  have ht₁ : T₁ ≤ t - 1 := by linarith [le_max_left T₁ T₂]
  have ht₂ : T₂ ≤ t - 1 := by linarith [le_max_right T₁ T₂]
  have ht0 : 0 ≤ t - 1 := hT₁.trans ht₁
  have hmem : z (t - 1) ∈ K := ⟨stays_admissible hP hz h0 ht0, h1 _ ht₁, h2 _ ht₂⟩
  have hzt : z t = Φ.φ 1 (z (t - 1)) := by
    rw [hΦu z hz h0 t (by linarith), hΦu z hz h0 (t - 1) ht0, ← Φ.add _ h0 _ _ ht0 zero_le_one,
      sub_add_cancel]
  have h3 : ∀ l, η₀ ≤ (fractions ι).q (i, l) (z t) := fun l => by
    rw [hzt]
    exact (hη₀le _).trans (hle _ _ hmem)
  exact ⟨h3 0, h3 1, h3 2, h3 3, h3 4⟩

/-- **Two variants persist if each can invade the other**, for any number of cities and all rates.
The statement is in `SIRS/TwoVariants/PersistenceStatement.lean`. -/
theorem persistenceTheorem : PersistenceStatement := by
  intro n P h₁ h₂ hR₁ hR₂
  have hP := nonneg_of_valid h₁ h₂
  obtain ⟨e₁, he₁, hs₁⟩ := settlesAlone₁_of_valid hP h₁ hR₁
  obtain ⟨e₂, he₂, hs₂⟩ := settlesAlone₂_of_valid hP h₂ hR₂
  refine ⟨fun s hs => exists_unique_solution hP hs, ofSingle e₁, (ofSingle e₂).swap, hs₁, hs₂,
    invades₂_of_number hP h₂.irreducible fun i => ?_,
    invades₁_of_number hP h₁.irreducible fun i => ?_, bothPersist h₁ h₂ hR₁ hR₂ hs₁ hs₂⟩
  · rw [ofSingle_x]; exact he₁.x_pos h₁ i
  · rw [State.swap_x, ofSingle_x]; exact he₂.x_pos h₂ i

/-- **Both variants persist in the example with three cities.** -/
theorem threeCityPersistence : ThreeCityPersistence := by
  obtain ⟨-, -, e₁, e₂, hs₁, hs₂, ⟨h1, -⟩, ⟨h2, -⟩⟩ := threeCityTheorem
  exact bothPersist single₁_valid single₂_valid one_lt_R0₁ one_lt_R0₂ hs₁ hs₂ h1 h2

end SIRS.TwoVariants

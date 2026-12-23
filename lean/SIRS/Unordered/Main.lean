module

public import SIRS.Unordered.CityWeights
public import SIRS.Unordered.Extinction
public import SIRS.Unordered.Statement
public import SIRS.Unordered.Threshold

@[expose] public section

/-!
# The threshold theorem without an order between the death rates

`Unified.Unordered.thresholdTheorem`: a proof of `Unified.Unordered.ThresholdTheorem` as stated in
`SIRS/Unordered/Statement.lean`.

`conditionK_of_valid` and `unified_of_unordered`: the theorem with the order (`Unified.ThresholdTheorem`) is
the special case in which every city satisfies condition (K).
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- The balance equations of one city at an equilibrium with infection. -/
theorem city_balance (hF : P.field e = 0) (i : ι) :
    P.γ i * e.y i + P.ν i * e.x i = (P.δ i + P.μR i) * e.z i ∧
    P.μS i + P.δ i * e.z i - (P.μS i + P.ν i) * e.x i = (P.γ i + P.μI i) * e.y i ∧
    e.x i * force P e i = (P.γ i + P.μI i) * e.y i := by
  have h1 : P.μS i * (1 - e.x i) - P.ν i * e.x i + P.δ i * e.z i - e.x i * force P e i = 0 :=
    congrFun (congrArg Prod.fst hF) i
  have h2 : e.x i * force P e i - (P.γ i + P.μI i) * e.y i = 0 :=
    congrFun (congrArg (fun s => s.2.1) hF) i
  have h3 : P.γ i * e.y i + P.ν i * e.x i - (P.δ i + P.μR i) * e.z i = 0 :=
    congrFun (congrArg (fun s => s.2.2) hF) i
  exact ⟨by linarith, by linarith, by linarith⟩

theorem openCity (hP : Valid P) (hin : e ∈ Inner ι) (hF : P.field e = 0) {i : ι} (h : 0 < P.μS i) :
    OpenCity (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i) :=
  ⟨hP.γ_pos i, hP.δ_pos i, hP.ν_nonneg i, h, (hP.opened i h).1, (hP.opened i h).2, (hin i).1,
    (hin i).2.1, (hin i).2.2, (city_balance hF i).1, (city_balance hF i).2.1⟩

/-- A closed city has suitable weights. -/
theorem exists_weights_of_closed (hP : Valid P) (he : e ∈ P.admissible) (hin : e ∈ Inner ι)
    (hF : P.field e = 0) {i : ι} (h : P.μS i = 0) :
    ∃ t w κ, GoodWeights (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
      t w κ := by
  obtain ⟨hI, hR⟩ := hP.closed i h
  have h1 : City (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i) :=
    ⟨hP.γ_pos i, hP.δ_pos i, hP.ν_nonneg i, h.ge, (h.trans hI.symm).le, (h.trans hR.symm).le,
      fun _ => (hR.trans hI.symm).le, fun _ => ⟨hI, hR⟩, (hin i).1, (hin i).2.1, (hin i).2.2,
      (city_balance hF i).1, (city_balance hF i).2.1, (he i).2.2.2⟩
  exact h1.exists_of_closed h

/-- **The equilibrium with infection is stable**, for all positive death rates. -/
theorem stable_endemic (hP : Valid P) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : StableIn P.field P.admissible e := by
  have hin := inner_of_equilibrium hP he hI hF
  refine stable_of_cityV hP he hI hF fun i => ?_
  rcases (hP.μS_nonneg i).eq_or_lt with h | h
  · obtain ⟨t, w, κ, hW⟩ := exists_weights_of_closed hP he hin hF h.symm
    obtain ⟨v, vx, vy, vz, hv, hpos, -, -⟩ :=
      exists_cityV_of_weights (hin i).1 (hin i).2.1 (hin i).2.2 hW univ
    refine ⟨_, _, v, vx, vy, vz, hv, univ_mem, ?_, hpos⟩
    have h1 : ∀ᶠ p in 𝓝 (e.x i, e.y i, e.z i), 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 :=
      (continuous_fst.continuousAt.eventually (eventually_gt_nhds (hin i).1)).and
        (((continuous_fst.comp continuous_snd).continuousAt.eventually
          (eventually_gt_nhds (hin i).2.1)).and
        ((continuous_snd.comp continuous_snd).continuousAt.eventually
          (eventually_gt_nhds (hin i).2.2)))
    exact h1.mono fun p hp hs => ⟨hp.1, hp.2.1, hp.2.2, hs⟩
  · obtain ⟨Dom, Fs, v, vx, vy, vz, hv, h1, h2, h3⟩ :=
      exists_cityV_local (openCity hP hin hF h) (city_balance hF i).2.2
    exact ⟨Dom, Fs, v, vx, vy, vz, hv, h1, Filter.mem_of_superset h2 fun p hp _ => hp, h3⟩

/-- **All solutions with infection converge** if every city satisfies condition (K) or condition (B). -/
theorem tendsto_endemic (hP : Valid P) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) (hKB : ∀ i, ConditionK P i ∨ ConditionB P e i) {u : ℝ → State ι}
    (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible) (h1 : u 0 ∈ infected ι) :
    Tendsto u atTop (𝓝 e) := by
  have hin := inner_of_equilibrium hP he hI hF
  refine tendsto_of_cityV hP he hI hF (fun i => ?_) hu h0 h1
  have hw : (∃ t w κ, GoodWeights (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i)
      (e.z i) t w κ) → ∃ Dom v vx vy vz,
      CityV (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
        Dom (Ici 0) v vx vy vz ∧
      (∀ x y z, 0 < x → 0 < y → 0 < z → (P.μS i = 0 → x + y + z = 1) → (x, y, z) ∈ Dom) ∧
      (∀ p ∈ Dom, 0 ≤ v p) ∧ ∀ b, ∃ K ⊆ Dom, IsCompact K ∧ ∀ p ∈ Dom, v p ≤ b → p ∈ K := by
    rintro ⟨t, w, κ, hW⟩
    obtain ⟨v, vx, vy, vz, hv, -, h2, h3⟩ :=
      exists_cityV_of_weights (hin i).1 (hin i).2.1 (hin i).2.2 hW (Ici 0)
    exact ⟨_, v, vx, vy, vz, hv, fun x y z x0 y0 z0 hs => ⟨x0, y0, z0, hs⟩, h2, h3⟩
  rcases (hP.μS_nonneg i).eq_or_lt with h | h
  · exact hw (exists_weights_of_closed hP he hin hF h.symm)
  · rcases hKB i with hK | hB
    · exact hw (exists_weights_of_K (openCity hP hin hF h) hK)
    · exact exists_cityV_of_boundB (openCity hP hin hF h) (city_balance hF i).2.2 hB.2

/-- **The threshold theorem without an order between the death rates**, exactly as stated in
`SIRS/Unordered/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun n P hP => by
  refine ⟨fun s hs => exists_unique_solution hP hs, fun hR => ⟨fun e he hI hF => ?_,
    extinction_of_R0_le_one hP hR⟩, fun hR => ?_⟩
  · have h1 := (extinction_of_R0_le_one hP hR).2 _ (solves_const hF) he
    obtain ⟨i, hi⟩ := hI
    rw [tendsto_nhds_unique tendsto_const_nhds h1] at hi
    exact hi rfl
  · obtain ⟨e, he, hI, hF⟩ := hP.exists_equilibrium hR
    exact ⟨not_stable_diseaseFree hP hR, fun u hu h0 h1 => tendsto_of_not_infected hP hu h0 h1,
      e, he, hI, hF, fun e' he' hI' hF' => equilibrium_unique hP he hI hF he' hI' hF',
      stable_endemic hP he hI hF, fun hKB u hu h0 h1 => tendsto_endemic hP he hI hF hKB hu h0 h1⟩

/-! ### The theorem with the order is a special case -/

omit [Fintype ι] in
theorem valid_of_valid (hP : P.Valid) : Valid P where
  irreducible := hP.irreducible
  saturating := hP.saturating
  γ_pos := hP.γ_pos
  δ_pos := hP.δ_pos
  ν_nonneg := hP.ν_nonneg
  deaths i := by
    rcases (hP.μS_nonneg i).eq_or_lt with h | h
    · exact Or.inr ⟨h.symm, hP.closed i h.symm⟩
    · exact Or.inl ⟨h, h.trans_le (hP.μS_le_μI i), h.trans_le (hP.μS_le_μR i)⟩

omit [Fintype ι] in
/-- The order between the death rates implies condition (K). -/
theorem conditionK_of_valid (hP : P.Valid) (i : ι) : ConditionK P i := by
  intro τ hτ hroot
  have hγ := hP.γ_pos i
  have hδ := hP.δ_pos i
  have hI := hP.μS_le_μI i
  have hR := hP.μS_le_μR i
  have key : (P.γ i * τ + P.δ i) * (τ - 1) = (P.μI i - P.μR i) * τ := by linear_combination hroot
  have hg : 0 < P.γ i * τ + P.δ i := by positivity
  rcases le_or_gt (P.γ i) (P.ν i) with h | h
  · rcases h.eq_or_lt with h | h
    · rw [← h]; linarith
    · have h1 : 1 ≤ τ := by
        have h2 := mul_nonneg (sub_nonneg.2 (hP.μR_le_μI i h)) hτ.le
        linarith [nonneg_of_mul_nonneg_right (key ▸ h2) hg]
      linarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h1)]
  · rcases le_or_gt τ 1 with h1 | h1
    · linarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h1)]
    · -- `(γ - ν) (τ - 1) ≤ γ (τ - 1) ≤ μI - μR ≤ μI - μS`
      have h2 : P.γ i * (τ - 1) * τ ≤ (P.μI i - P.μR i) * τ := by
        linarith [mul_nonneg hδ.le (sub_nonneg.2 h1.le)]
      have h3 := le_of_mul_le_mul_right h2 hτ
      linarith [mul_nonneg (hP.ν_nonneg i) (sub_nonneg.2 h1.le)]

/-- `Unified.ThresholdTheorem` follows from `ThresholdTheorem`. -/
theorem unified_of_unordered (h : ThresholdTheorem) : Unified.ThresholdTheorem := fun n P hP => by
  obtain ⟨h1, h2, h3⟩ := h n P (valid_of_valid hP)
  refine ⟨h1, h2, fun hR => ?_⟩
  obtain ⟨a, b, e, he, hI, hF, hu, hs, hc⟩ := h3 hR
  exact ⟨a, b, e, he, hI, hF, hu, hs, hc fun i => Or.inl (conditionK_of_valid hP i)⟩

end SIRS.Unified.Unordered

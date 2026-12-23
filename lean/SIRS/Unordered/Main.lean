module

public import SIRS.Unordered.CityWeights
public import SIRS.Unordered.DoubleRegion
public import SIRS.Unordered.Extinction
public import SIRS.Unordered.Statement
public import SIRS.Unordered.Threshold

@[expose] public section

/-!
# The threshold theorem without an order between the death rates

`Unified.Unordered.thresholdTheorem`: a proof of `Unified.Unordered.ThresholdTheorem` as stated in
`SIRS/Unordered/Statement.lean`.

`conditionZ_of_double`: condition (Z) if the susceptible die at most twice as fast as the infected and the
immune, and `ν ≤ 2 γ` or `μR ≤ μI`.

`unified_of_unordered`: the theorem with the order (`Unified.ThresholdTheorem`) is a special case. There every
city satisfies condition (K), which is stronger than (Z).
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

/-- **Condition (K)** on the rates of city `i`. It is the case of condition (Z) without the factor `2`. -/
def ConditionK (P : Params ι) (i : ι) : Prop :=
  ∀ τ, 0 < τ → P.γ i * τ ^ 2 - ((P.γ i + P.μI i) - (P.δ i + P.μR i)) * τ - P.δ i = 0 →
    (P.γ i - P.ν i) * τ ≤ P.γ i - P.ν i + P.μI i - P.μS i

/-- **All solutions with infection converge** if every city satisfies condition (Z) or condition (B). -/
theorem tendsto_endemic [DecidableEq ι] (hP : Valid P) (hR : 1 < P.R0) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) (hZB : ∀ i, ConditionZ P i ∨ ConditionB P e i) {u : ℝ → State ι}
    (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible) (h1 : u 0 ∈ infected ι) :
    Tendsto u atTop (𝓝 e) := by
  have hin := inner_of_equilibrium hP he hI hF
  refine tendsto_of_cityV hP he hI hF (fun i => ?_) hu h0 h1
  -- a domain that contains all states with positive numbers is entered and not left
  have hall : ∀ Dom : Set (ℝ × ℝ × ℝ),
      (∀ x y z, 0 < x → 0 < y → 0 < z → (P.μS i = 0 → x + y + z = 1) → (x, y, z) ∈ Dom) →
      ∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ infected ι →
        (cityAt (u 0) i ∈ Dom → ∀ t, 0 ≤ t → cityAt (u t) i ∈ Dom) ∧
        ∃ T, ∀ t, T ≤ t → cityAt (u t) i ∈ Dom := fun Dom hD u hu h0 h1 => by
    have h2 : ∀ t, 0 < t → cityAt (u t) i ∈ Dom := fun t ht => by
      obtain ⟨h3, h4, h5⟩ := inner_of_infected hP hu h0 h1 ht i
      exact hD _ _ _ h3 h4 h5 (stays_admissible hP hu h0 ht.le i).2.2.2
    refine ⟨fun h t ht => ?_, 1, fun t ht => h2 t (by linarith)⟩
    rcases ht.eq_or_lt with h3 | h3
    · rw [← h3]; exact h
    · exact h2 t h3
  have hw : (∃ t w κ, GoodWeights (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i)
      (e.z i) t w κ) → ∃ Dom v vx vy vz,
      CityV (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
        Dom (Ici 0) v vx vy vz ∧
      (∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ infected ι →
        (cityAt (u 0) i ∈ Dom → ∀ t, 0 ≤ t → cityAt (u t) i ∈ Dom) ∧
        ∃ T, ∀ t, T ≤ t → cityAt (u t) i ∈ Dom) ∧
      (∀ p ∈ Dom, 0 ≤ v p) ∧ ∀ b, ∃ K ⊆ Dom, IsCompact K ∧ ∀ p ∈ Dom, v p ≤ b → p ∈ K := by
    rintro ⟨t, w, κ, hW⟩
    obtain ⟨v, vx, vy, vz, hv, -, h2, h3⟩ :=
      exists_cityV_of_weights (hin i).1 (hin i).2.1 (hin i).2.2 hW (Ici 0)
    exact ⟨_, v, vx, vy, vz, hv, hall _ fun x y z x0 y0 z0 hs => ⟨x0, y0, z0, hs⟩, h2, h3⟩
  rcases (hP.μS_nonneg i).eq_or_lt with h | h
  · exact hw (exists_weights_of_closed hP he hin hF h.symm)
  · have hO := openCity hP hin hF h
    rcases hZB i with hZ | hB
    · by_cases hK : ConditionK P i
      · exact hw (exists_weights_of_K hO hK)
      · -- between (K) and (Z)
        unfold ConditionK at hK
        push Not at hK
        obtain ⟨τ, hτ, hroot, hK⟩ := hK
        obtain ⟨q₁, q₂, k, T, g, gx, κ, c, n⟩ := Double.exists_num hO hτ (by linarith) (by linarith)
          (by linarith [hZ τ hτ hroot])
        obtain ⟨v, vx, vy, vz, hv, h2, h3⟩ := n.exists_cityV
        exact ⟨_, v, vx, vy, vz, hv, fun u hu h0 h1 => Double.region_of_num n hP hR hu h0 h1, h2, h3⟩
    · obtain ⟨Dom, v, vx, vy, vz, hv, h1, h2⟩ :=
        exists_cityV_of_boundB hO (city_balance hF i).2.2 hB.2
      exact ⟨Dom, v, vx, vy, vz, hv, hall Dom h1, h2⟩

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
      stable_endemic hP he hI hF, fun hZB u hu h0 h1 => tendsto_endemic hP hR he hI hF hZB hu h0 h1⟩

/-! ### Condition (B) without vaccination -/

/-- **Condition (B) without vaccination.** If `μS ≤ γ + μI + δ + μR`, it is enough that at the equilibrium
fewer than twice as many people lose their immunity as susceptible people die. -/
theorem conditionB_of_no_vaccination (hP : Valid P) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) {i : ι} (h : 0 < P.μS i) (hν : P.ν i = 0)
    (hS : P.μS i ≤ P.γ i + P.μI i + (P.δ i + P.μR i)) (hz : P.δ i * e.z i < 2 * (P.μS i * e.x i)) :
    ConditionB P e i := by
  have hin := inner_of_equilibrium hP he hI hF
  have hX := (hin i).1
  have hγ := hP.γ_pos i
  have hδ := hP.δ_pos i
  obtain ⟨mI, mR⟩ := hP.opened i h
  obtain ⟨T, hT0, hT⟩ := x_of_equilibrium hP i
  have hx1 : e.x i < 1 := by
    have h1 : P.x₀ i = 1 := by
      have := hP.waning_pos i
      rw [Params.x₀, ite_eq_right h.ne', hν]
      field_simp
      ring
    have h2 := mul_pos hT0 (hin i).2.1
    rw [hT e he hF, h1]
    linarith
  obtain ⟨-, b2, b3⟩ := city_balance hF i
  obtain ⟨F, hFd⟩ : ∃ F, F = ∑ j, P.W i j * P.g i j (e.y j) := ⟨_, rfl⟩
  have b4 : e.x i * F = P.μS i + P.δ i * e.z i - (P.μS i + P.ν i) * e.x i := by
    rw [hFd]; exact b3.trans b2.symm
  have hm : margin (P.μS i + P.ν i) (P.γ i + P.μI i) (P.δ i + P.μR i) (P.γ i) (P.δ i) (P.ν i)
      = P.μS i := by
    have hL : 0 < (P.γ i + P.μI i) * (P.δ i + P.μR i) - P.γ i * P.δ i := by
      have := mul_pos hγ mR
      have := mul_pos mI hδ
      have := mul_pos mI mR
      linarith
    unfold margin
    rw [hν, add_zero, mul_zero, sub_zero]
    refine min_eq_left (le_min ?_ ?_)
    · rw [le_div_iff₀ hL]
      linarith [mul_pos h (mul_pos hγ hδ)]
    · rw [le_div_iff₀ (by positivity)]
      linarith [mul_nonneg (mul_pos hγ hδ).le (sub_nonneg.2 hS)]
  have hp : P.μS i / ((P.μS i + P.ν i) * e.x i) = 1 / e.x i := by
    rw [hν, add_zero]; field_simp
  have hp1 : 1 < 1 / e.x i := (one_lt_div hX).2 hx1
  refine ⟨h, ?_⟩
  rw [hm, hp, ← hFd]
  rw [hν, add_zero] at b4 ⊢
  have h1 : F < P.μS i * (1 + 1 / e.x i) := by
    have h2 : P.μS i * (1 + 1 / e.x i) = P.μS i * (e.x i + 1) / e.x i := by field_simp
    rw [h2, lt_div_iff₀ hX]
    linarith
  refine ⟨fun _ => ⟨h1, h1.trans_le ?_⟩, fun h2 => absurd h2 hp1.le.not_gt⟩
  linarith [mul_le_mul_of_nonneg_left hp1.le h.le]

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

omit [Fintype ι] in
/-- Condition (K) holds in closed cities. -/
theorem conditionK_of_closed (hP : Valid P) {i : ι} (h : P.μS i = 0) : ConditionK P i := by
  intro τ hτ hroot
  obtain ⟨hI, hR⟩ := hP.closed i h
  have hγ := hP.γ_pos i
  have hδ := hP.δ_pos i
  rw [hI, hR] at hroot
  have h1 : (P.γ i * τ + P.δ i) * (τ - 1) = 0 := by linear_combination hroot
  have h2 : P.γ i * τ + P.δ i ≠ 0 := by positivity
  have h3 : τ = 1 := by linarith [(mul_eq_zero.1 h1).resolve_left h2]
  rw [h, hI, h3]
  linarith

omit [Fintype ι] in
/-- Condition (K) implies condition (Z). -/
theorem conditionZ_of_conditionK (hP : Valid P) {i : ι} (h : ConditionK P i) : ConditionZ P i := by
  intro τ hτ hroot
  have h1 := h τ hτ hroot
  -- `0 ≤ μI + γ (1 - τ)`
  have h2 : 0 ≤ P.γ i + P.μI i - P.γ i * τ := by
    rcases (hP.μS_nonneg i).eq_or_lt with h2 | h2
    · obtain ⟨hI, hR⟩ := hP.closed i h2.symm
      have hγ := hP.γ_pos i
      have hδ := hP.δ_pos i
      rw [hI, hR] at hroot
      have h3 : (P.γ i * τ + P.δ i) * (τ - 1) = 0 := by linear_combination hroot
      have h4 : P.γ i * τ + P.δ i ≠ 0 := by positivity
      have h5 : τ = 1 := by linarith [(mul_eq_zero.1 h3).resolve_left h4]
      rw [hI, h5]
      linarith
    · exact (Double.q₁_pos (hP.γ_pos i) (hP.δ_pos i) (hP.opened i h2).1 (hP.opened i h2).2 hτ
        (by linarith)).le
  linarith

omit [Fintype ι] in
/-- **The susceptible may die twice as fast.** Condition (Z) holds if `μS ≤ 2 μI`, `μS ≤ 2 μR`, and `ν ≤ 2 γ`
or `μR ≤ μI`. -/
theorem conditionZ_of_double (hP : Valid P) {i : ι} (hI : P.μS i ≤ 2 * P.μI i)
    (hR : P.μS i ≤ 2 * P.μR i) (h : P.ν i ≤ 2 * P.γ i ∨ P.μR i ≤ P.μI i) : ConditionZ P i := by
  intro τ hτ hroot
  have hγ := hP.γ_pos i
  have hδ := hP.δ_pos i
  have hν := hP.ν_nonneg i
  have key : (P.γ i * τ + P.δ i) * (τ - 1) = (P.μI i - P.μR i) * τ := by linear_combination hroot
  have hg : 0 < P.γ i * τ + P.δ i := by positivity
  rcases le_or_gt 1 τ with h1 | h1
  · -- `μI + γ (1 - τ) = μR + δ (1 - 1 / τ) ≥ μR`
    have h2 : P.μR i * τ ≤ (P.γ i + P.μI i - P.γ i * τ) * τ := by
      linarith [mul_nonneg hδ.le (sub_nonneg.2 h1)]
    have h3 := le_of_mul_le_mul_right h2 hτ
    linarith [mul_nonneg hν (sub_nonneg.2 h1)]
  · have h2 : P.ν i ≤ 2 * P.γ i := h.resolve_right fun h2 => by
      have h3 := mul_nonneg (sub_nonneg.2 h2) hτ.le
      linarith [nonneg_of_mul_nonneg_right (key ▸ h3) hg]
    linarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1.le)]

omit [Fintype ι] in
/-- Condition (Z) holds in closed cities. -/
theorem conditionZ_of_closed (hP : Valid P) {i : ι} (h : P.μS i = 0) : ConditionZ P i :=
  conditionZ_of_conditionK hP (conditionK_of_closed hP h)

/-- `Unified.ThresholdTheorem` follows from `ThresholdTheorem`. -/
theorem unified_of_unordered (h : ThresholdTheorem) : Unified.ThresholdTheorem := fun n P hP => by
  obtain ⟨h1, h2, h3⟩ := h n P (valid_of_valid hP)
  refine ⟨h1, h2, fun hR => ?_⟩
  obtain ⟨a, b, e, he, hI, hF, hu, hs, hc⟩ := h3 hR
  exact ⟨a, b, e, he, hI, hF, hu, hs, hc fun i => Or.inl
    (conditionZ_of_conditionK (valid_of_valid hP) (conditionK_of_valid hP i))⟩

end SIRS.Unified.Unordered

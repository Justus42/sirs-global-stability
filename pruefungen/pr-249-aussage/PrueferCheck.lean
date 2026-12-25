module

public import SIRS.LateWaning.Statement
public import SIRS.ImmuneStages.Example
public import SIRS.TwoCity.CoupledExamples

public section
open Set Filter Topology
namespace SIRS.LateWaning
open ImmuneStages (admissible infected)

/-- 1. The statement with all definitions written out. A state is `(y, z₁, z₂)`. -/
example : ThresholdTheorem ↔ ∀ (n : ℕ) (P : Params (Fin n)),
    (P.W.IsIrreducible ∧ (∀ i, 0 < P.γ i) ∧ (∀ i, 0 ≤ P.ε i) ∧ (∀ i, 0 < P.δ₁ i) ∧
      ∀ i, 0 < P.δ₂ i) →
    let F : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
      fun s => (fun i => (1 - s.1 i - s.2.1 i - s.2.2 i) * ∑ j, P.W i j * s.1 j - P.γ i * s.1 i,
        fun i => P.γ i * s.1 i - (P.δ₁ i + P.ε i) * s.2.1 i,
        fun i => P.δ₁ i * s.2.1 i - P.δ₂ i * s.2.2 i)
    let Adm : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
      {s | ∀ i, 0 ≤ 1 - s.1 i - s.2.1 i - s.2.2 i ∧ 0 ≤ s.1 i ∧ 0 ≤ s.2.1 i ∧ 0 ≤ s.2.2 i}
    let Sol : (ℝ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) → Prop :=
      fun u => ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (F (u t)) (Ici 0) t
    let Stable : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → Prop := fun e =>
      ∀ r : ℝ, r > 0 → ∃ η : ℝ, η > 0 ∧ ∀ u, Sol u → u 0 ∈ Adm → dist (u 0) e < η →
        ∀ t : ℝ, 0 ≤ t → dist (u t) e < r
    let R := spectralRadius ℂ
      ((Matrix.of fun i j => P.W i j / P.γ j).map (algebraMap ℝ ℂ))
    (∀ s ∈ Adm, ∃ u, u 0 = s ∧ Sol u ∧ (∀ t : ℝ, 0 ≤ t → u t ∈ Adm) ∧
      ∀ v, v 0 = s → Sol v → ∀ t : ℝ, 0 ≤ t → v t = u t) ∧
    (R ≤ 1 → (∀ e ∈ Adm, (∃ i, e.1 i ≠ 0) → F e ≠ 0) ∧ Stable (0, 0, 0) ∧
      ∀ u, Sol u → u 0 ∈ Adm → Tendsto u atTop (𝓝 (0, 0, 0))) ∧
    (1 < R → ¬ Stable (0, 0, 0) ∧
      (∀ u, Sol u → u 0 ∈ Adm → ¬ (∃ i, (u 0).1 i ≠ 0) → Tendsto u atTop (𝓝 (0, 0, 0))) ∧
      ∃ e ∈ Adm, (∃ i, e.1 i ≠ 0) ∧ F e = 0 ∧
        (∀ e' ∈ Adm, (∃ i, e'.1 i ≠ 0) → F e' = 0 → e' = e) ∧ Stable e ∧
        ∀ u, Sol u → u 0 ∈ Adm → (∃ i, (u 0).1 i ≠ 0) → Tendsto u atTop (𝓝 e)) :=
  forall₂_congr fun _ _ => ⟨fun h hP => h ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩,
    fun h hP => h ⟨hP.1, hP.2, hP.3, hP.4, hP.5⟩⟩

/-- 2. `ε = 0` gives back the theorem with two stages that is already on `main`. -/
theorem gives_immuneStages (h : ThresholdTheorem) : ImmuneStages.ThresholdTheorem := by
  intro n P hP
  have := h n ⟨P.W, P.γ, 0, P.δ₁, P.δ₂⟩
    ⟨hP.1, hP.2, fun _ => le_rfl, hP.3, hP.4⟩
  have hF : (⟨P.W, P.γ, 0, P.δ₁, P.δ₂⟩ : Params (Fin n)).field = P.field := by
    funext s
    simp [Params.field, ImmuneStages.Params.field, Params.dy, Params.dz₁, Params.dz₂,
      ImmuneStages.Params.dy, ImmuneStages.Params.dz₁, ImmuneStages.Params.dz₂, funext_iff]
  rw [hF] at this
  exact this

/-- 3. For `ε i = δ₂ i` the sum `z₁ + z₂` follows the equation of one state of protection. -/
theorem constant_risk (P : Params ι) (s : State ι) (i : ι) (h : P.ε i = P.δ₂ i) :
    P.dz₁ s i + P.dz₂ s i = P.γ i * s.y i - P.δ₂ i * (s.z₁ i + s.z₂ i) := by
  simp only [Params.dz₁, Params.dz₂, h]; ring

theorem R0_eq {n : ℕ} (P : Params (Fin n)) (hP : P.Valid) :
    P.R0 = (SIRS.Params.mk P.W P.γ P.γ).R0 :=
  spectralRadius_div_eq_R0 P.W (fun i => (hP.γ_pos i).ne') _

/-- 4. Two cities, rising risk in the first (`0 < ε < δ₂`), falling risk in the second. -/
noncomputable def mixed (g : ℝ) : Params (Fin 2) :=
  ⟨!![1, 2; 3, 1], fun _ => g, ![1 / 10, 2], ![1, 3], ![1, 1 / 5]⟩

theorem mixed_valid {g : ℝ} (hg : 0 < g) : (mixed g).Valid where
  irreducible := SIRS.Examples.isIrreducible_of_pos fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [mixed]
  γ_pos _ := hg
  ε_nonneg i := by fin_cases i <;> norm_num [mixed]
  δ₁_pos i := by fin_cases i <;> norm_num [mixed]
  δ₂_pos i := by fin_cases i <;> norm_num [mixed]

theorem mixed_risk (g : ℝ) : (mixed g).ε 0 < (mixed g).δ₂ 0 ∧ (mixed g).δ₂ 1 < (mixed g).ε 1 := by
  norm_num [mixed]

theorem mixed_not_le : ¬ (mixed 1).R0 ≤ 1 := by
  have hv := mixed_valid one_pos
  have hs : (SIRS.Params.mk (mixed 1).W (mixed 1).γ (mixed 1).γ).Valid :=
    ⟨hv.1, hv.2, hv.2⟩
  rw [R0_eq _ hv, R0_le_one_iff hs]
  rintro ⟨v, h0, h1⟩
  have a0 := h1 0
  have a1 := h1 1
  have b0 := h0 0
  have b1 := h0 1
  norm_num [mixed, Fin.sum_univ_two] at a0 a1
  linarith

theorem mixed_le : (mixed 4).R0 ≤ 1 := by
  have hv := mixed_valid (g := 4) (by norm_num)
  have hs : (SIRS.Params.mk (mixed 4).W (mixed 4).γ (mixed 4).γ).Valid :=
    ⟨hv.1, hv.2, hv.2⟩
  rw [R0_eq _ hv, R0_le_one_iff hs]
  exact ⟨fun _ => 1, fun _ => one_pos, fun i => by
    fin_cases i <;> norm_num [mixed, Fin.sum_univ_two]⟩

/-- 5. A concrete endemic equilibrium with `δ₂ < ε`: `x = 1/4, y = 3/10, z₁ = 3/20, z₂ = 3/10`. -/
noncomputable def one : Params (Fin 1) :=
  ⟨!![4], fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1 / 2⟩

theorem one_equilibrium :
    let e : State (Fin 1) := (fun _ => 3 / 10, fun _ => 3 / 20, fun _ => 3 / 10)
    e ∈ admissible (Fin 1) ∧ e ∈ infected (Fin 1) ∧ one.field e = 0 := by
  refine ⟨fun i => ?_, ⟨0, ?_⟩, ?_⟩
  · norm_num [ImmuneStages.State.x, ImmuneStages.State.y, ImmuneStages.State.z₁, ImmuneStages.State.z₂]
  · norm_num [ImmuneStages.State.y]
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      fin_cases i <;> norm_num [Params.field, Params.dy, Params.dz₁, Params.dz₂, one, ImmuneStages.State.x,
        ImmuneStages.State.y, ImmuneStages.State.z₁, ImmuneStages.State.z₂]

/-- 6. `0 < δ₂` cannot be weakened to `0 ≤ δ₂`: if in ONE city protection never ends in the second
state, there is no equilibrium with infection in that city, for any network. -/
theorem no_infection_of_lifelong {n : ℕ} (P : Params (Fin n)) (i : Fin n) (hγ : P.γ i ≠ 0)
    (h1 : P.δ₁ i ≠ 0) (h2 : P.δ₂ i = 0) (e : State (Fin n)) (he : P.field e = 0) : e.y i = 0 := by
  have a := congrFun (congrArg (fun s => s.2.2) he) i
  have b := congrFun (congrArg (fun s => s.2.1) he) i
  have hz : e.z₁ i = 0 := by simpa [Params.field, Params.dz₂, h2, h1] using a
  simpa [Params.field, Params.dz₁, hz, hγ] using b

theorem law_fails_of_lifelong (P : Params (Fin 1)) (hγ : P.γ 0 ≠ 0) (h1 : P.δ₁ 0 ≠ 0)
    (h2 : P.δ₂ 0 = 0) (hR : 1 < P.R0) :
    ¬ ThresholdLaw P.field (admissible (Fin 1)) (infected (Fin 1)) (ImmuneStages.diseaseFree (Fin 1)) P.R0 := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, -, e, -, ⟨i, hi⟩, hF, -⟩ := h hR
  exact hi (Subsingleton.elim 0 i ▸ no_infection_of_lifelong P 0 hγ h1 h2 e hF)

/-- 7. One city: the assumption on `W` is exactly `0 < W`. -/
theorem one_city (A : Matrix (Fin 1) (Fin 1) ℝ) : A.IsIrreducible ↔ 0 < A 0 0 := by
  constructor
  · intro h
    refine (h.nonneg 0 0).lt_of_ne' fun h0 => ?_
    let _ := Matrix.toQuiver A
    obtain ⟨p, hp⟩ := h.connected 0 0
    cases p with
    | nil => exact absurd hp (lt_irrefl _)
    | @cons b _ q a =>
      have h1 := a.down
      have h2 : A b 0 = A 0 0 := congrArg (A · 0) (Subsingleton.elim b 0)
      exact h1.ne' (h2.trans h0)
  · exact fun h => SIRS.Examples.isIrreducible_of_pos fun i j => by
      rwa [Subsingleton.elim i 0, Subsingleton.elim j 0]

/-- 8. Without infection at the start the conclusion for `1 < R0` would be false: "infected" is
needed. -/
theorem needs_infection {n : ℕ} (P : Params (Fin n)) (e : State (Fin n))
    (hI : e ∈ infected (Fin n)) : ¬ ∀ u : ℝ → State (Fin n), Solves P.field u →
      u 0 ∈ admissible (Fin n) → Tendsto u atTop (𝓝 e) := by
  intro h
  have hf : P.field (ImmuneStages.diseaseFree (Fin n)) = 0 := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp [Params.field, Params.dy, Params.dz₁, Params.dz₂, ImmuneStages.diseaseFree, ImmuneStages.State.y, ImmuneStages.State.z₁,
        ImmuneStages.State.z₂]
  have h1 := h (fun _ => ImmuneStages.diseaseFree (Fin n)) (fun t _ => by
    rw [hf]; exact hasDerivWithinAt_const t _ _) (fun i => by
      simp [ImmuneStages.diseaseFree, ImmuneStages.State.x, ImmuneStages.State.y, ImmuneStages.State.z₁, ImmuneStages.State.z₂])
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨i, hi⟩ := hI
  exact hi (by rw [h2]; rfl)

/-- 9. Zero cities: only the case `R0 ≤ 1` occurs. -/
theorem no_city (P : Params (Fin 0)) : P.R0 ≤ 1 := by
  simp [Params.R0]

end SIRS.LateWaning

#print axioms SIRS.LateWaning.no_city
#print axioms SIRS.LateWaning.gives_immuneStages
#print axioms SIRS.LateWaning.mixed_not_le
#print axioms SIRS.LateWaning.mixed_le
#print axioms SIRS.LateWaning.one_equilibrium
#print axioms SIRS.LateWaning.law_fails_of_lifelong
#print axioms SIRS.LateWaning.one_city
#print axioms SIRS.LateWaning.needs_infection

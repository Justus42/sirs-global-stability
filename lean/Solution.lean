module

public import SIRS.Demography.Main
public import SIRS.ImmuneStages.Main
public import SIRS.ImmuneStages.ThreeStages
public import SIRS.Stages.Main
public import SIRS.TwoStage.Main
public import SIRS.Unified.SpecialCases
public import SIRS.Unordered.Main
public import SIRS.VaccinatedStages.Main

/-!
# The proofs for `Challenge.lean`

The proof development is the library `SIRS` of this project. This file repeats two definitions of
`Challenge.lean` that the library does not contain, `G` and `StrictLyapunov`, and derives the statements
of `Challenge.lean` from the theorems of the library.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The building block of `V`: `G q₀ q = q - q₀ - q₀ * log (q / q₀)`. For `q, q₀ > 0` it is `≥ 0`, it is `0`
only for `q = q₀`, and it grows without bound as `q` approaches `0`. -/
noncomputable def G (q₀ q : ℝ) : ℝ := q - q₀ - q₀ * Real.log (q / q₀)

/-- **`V` is a strict Lyapunov function** for the equilibrium `e` of the model `s' = F s`, on the set `Pos`
of states in which every city has susceptible, infected and immune people:

* `V` is `0` at `e` and positive at every other state in `Pos`;
* every admissible solution with infection at time `0` is in `Pos` at every time `t > 0`, and there the
  derivative of `V` along the solution is negative whenever the solution is not at `e`. -/
def StrictLyapunov (F : E → E) (Adm Inf Pos : Set E) (e : E) (V : E → ℝ) : Prop :=
  V e = 0 ∧ (∀ s ∈ Pos, s ≠ e → 0 < V s) ∧
    ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∈ Inf → ∀ t, 0 < t →
      u t ∈ Pos ∧ (u t ≠ e → ∃ d < 0, HasDerivAt (fun τ => V (u τ)) d t)

end Lyapunov

section Aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The form in which the library states its results on `V`. -/
theorem strictLyapunov_of {F : E → E} {Adm Inf Pos : Set E} {e : E} {V V' W : E → ℝ}
    (hW : ∀ s, V s = W s) (he : W e = 0)
    (hV : ∀ s ∈ Pos, 0 ≤ V s ∧ (V s = 0 ↔ s = e) ∧ V' s ≤ 0 ∧ (V' s = 0 ↔ s = e))
    (hu : ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∈ Inf → ∀ t, 0 < t →
      u t ∈ Pos ∧ HasDerivAt (fun τ => V (u τ)) (V' (u t)) t) :
    StrictLyapunov F Adm Inf Pos e W := by
  obtain rfl : V = W := funext hW
  refine ⟨he, fun s hs hne => ?_, fun u h1 h2 h3 t ht => ?_⟩
  · exact (hV s hs).1.lt_of_ne' fun h => hne ((hV s hs).2.1.1 h)
  · obtain ⟨h4, h5⟩ := hu u h1 h2 h3 t ht
    obtain ⟨-, -, h6, h7⟩ := hV _ h4
    exact ⟨h4, fun hne => ⟨_, h6.lt_of_ne fun h => hne (h7.1 h), h5⟩⟩

theorem G_self (q : ℝ) : G q q = 0 := by
  rcases eq_or_ne q 0 with rfl | h <;> simp [G, *]

end Aux

theorem threshold (n : ℕ) (P : Unified.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field P.admissible (Unified.infected (Fin n)) P.diseaseFree P.R0 := by
  exact Unified.thresholdTheorem n P hP

theorem lyapunov (n : ℕ) (P : Unified.Params (Fin n)) (hP : P.Valid) (e : Unified.State (Fin n))
    (he : e ∈ P.admissible) (hI : e ∈ Unified.infected (Fin n)) (hF : P.field e = 0) :
    ∃ c t w κ : Fin n → ℝ, (∀ i, 0 < c i ∧ 0 < t i ∧ 0 < w i ∧ 0 < κ i) ∧
      StrictLyapunov P.field P.admissible (Unified.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i)
          + w i * G (e.x i + e.y i + t i * e.z i) (s.x i + s.y i + t i * s.z i)
          + κ i * G (e.z i) (s.z i)) := by
  have hin := Unified.inner_of_equilibrium hP he hI hF
  have : Nonempty (Fin n) := ⟨hI.choose⟩
  obtain ⟨c, hc0, hc⟩ := exists_balancing_weights
    (A := fun i j => e.x i * (P.W i j * P.g i j (e.y j))) hP.irreducible
    (fun i j => mul_nonneg (hin i).1.le (mul_nonneg (hP.irreducible.nonneg i j)
      ((hP.saturating i j).pos (hin j).2.1).le))
    fun i j h => mul_pos (hin i).1 (mul_pos h ((hP.saturating i j).pos (hin j).2.1))
  choose t w κ hw using fun i => (hP.city he hin hF i).exists_weights
  have ht := fun i => (hw i).1
  have hW : ∀ k, 0 < Unified.coordWeight c w κ k := by
    rintro ⟨i, l⟩
    refine mul_pos (hc0 i) ?_
    fin_cases l
    · exact one_pos
    · exact one_pos
    · exact (hw i).2.1
    · exact (hw i).2.2.1
  have he' := (Unified.coord_pos ht).2 hin
  have hV : (fun s : Unified.State (Fin n) => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i)
      + w i * G (e.x i + e.y i + t i * e.z i) (s.x i + s.y i + t i * s.z i)
      + κ i * G (e.z i) (s.z i)))
      = Unified.GohSum.V (Unified.coord t) (Unified.coordWeight c w κ) e := by
    funext s
    rw [Unified.GohSum.V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_four]
    change _ = c i * 1 * G (e.x i) (s.x i) + c i * 1 * G (e.y i) (s.y i)
      + c i * w i * G (e.x i + e.y i + t i * e.z i) (s.x i + s.y i + t i * s.z i)
      + c i * κ i * G (e.z i) (s.z i)
    ring
  refine ⟨c, t, w, κ, fun i => ⟨hc0 i, ht i, (hw i).2.1, (hw i).2.2.1⟩, ?_⟩
  rw [hV]
  refine ⟨Unified.GohSum.V_self he', fun s hs hne => Unified.GohSum.V_pos hW he'
    (fun s h => Unified.State.ext fun i => ⟨h (i, 0), h (i, 1), h (i, 3)⟩)
    ((Unified.coord_pos ht).2 hs) hne, fun u hu h0 h1 τ hτ => ?_⟩
  have hpos := Unified.inner_of_infected hP hu h0 h1 hτ
  refine ⟨hpos, fun hne => ⟨_, Unified.Vdot_neg hP hin hF hc0 hc hw ?_ hpos hne,
    (Unified.GohSum.hasDerivWithinAt_V hu he' hτ.le
      ((Unified.coord_pos ht).2 hpos)).hasDerivAt (Ici_mem_nhds hτ)⟩⟩
  obtain ⟨v, hv0, hv, hadm, huniq⟩ := (Unified.thresholdTheorem n P hP).1 _ h0
  rw [huniq u rfl hu τ hτ.le]
  exact hadm τ hτ.le

theorem threshold_any_deaths (n : ℕ) (P : Unified.Params (Fin n)) (hP : Unified.Unordered.Valid P) :
    (∀ s ∈ P.admissible, ∃ u : ℝ → Unified.State (Fin n), u 0 = s ∧ Solves P.field u ∧
      (∀ t, 0 ≤ t → u t ∈ P.admissible) ∧
      ∀ v : ℝ → Unified.State (Fin n), v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t) ∧
    (P.R0 ≤ 1 →
      (∀ e ∈ P.admissible, e ∈ Unified.infected (Fin n) → P.field e ≠ 0) ∧
      StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u, Solves P.field u → u 0 ∈ P.admissible → Tendsto u atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.R0 →
      ¬ StableIn P.field P.admissible P.diseaseFree ∧
      (∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∉ Unified.infected (Fin n) →
        Tendsto u atTop (𝓝 P.diseaseFree)) ∧
      ∃ e ∈ P.admissible, e ∈ Unified.infected (Fin n) ∧ P.field e = 0 ∧
        (∀ e' ∈ P.admissible, e' ∈ Unified.infected (Fin n) → P.field e' = 0 → e' = e) ∧
        StableIn P.field P.admissible e ∧
        ((∀ i, Unified.Unordered.ConditionK P i ∨ Unified.Unordered.ConditionB P e i) →
          ∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ Unified.infected (Fin n) →
            Tendsto u atTop (𝓝 e))) := by
  exact Unified.Unordered.thresholdTheorem n P hP

theorem threshold_basic (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
      (Demography.diseaseFree (Fin n)) P.R0 := by
  exact (thresholdBehaviour_iff P).1 (Unified.gattiComo_thresholdTheorem n P hP)

theorem lyapunov_basic (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) (e : State (Fin n))
    (he : e ∈ Demography.admissible (Fin n)) (hI : e ∈ Demography.infected (Fin n))
    (hF : P.field e = 0) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      StrictLyapunov P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i) + e.y i * G (e.z i) (s.z i)) := by
  let Q : Demography.Params (Fin n) := ⟨P, 0⟩
  have hQF : Q.field = P.field := Demography.Params.field_of_μ_eq_zero rfl
  obtain ⟨⟨c, hc, hbal⟩, h⟩ := Demography.exists_lyapunov_function (P := Q) ⟨hP, fun _ => le_rfl⟩ he hI
    (by rw [hQF]; exact hF)
  obtain ⟨V, V', h1, h2, h3⟩ := h c hc hbal
  rw [hQF] at h3
  refine ⟨c, hc, strictLyapunov_of (V := V) (V' := V') (fun s => ?_) (by simp [G_self]) h2 h3⟩
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : c i * Q.δ i * e.y i / (Q.δ i + Q.μ i) = c i * e.y i := by
    change c i * P.δ i * e.y i / (P.δ i + 0) = _
    rw [add_zero, mul_right_comm, mul_div_cancel_right₀ _ (hP.δ_pos i).ne']
  rw [hw]
  simp only [G]
  ring

theorem threshold_stages (n : ℕ) (m : Fin n → ℕ) (P : Stages.Params fun i => Fin (m i)) (hP : P.Valid) :
    ThresholdLaw P.field (Stages.admissible _) P.infected (Stages.diseaseFree _) P.R0 := by
  exact Stages.thresholdTheorem n m P hP

theorem threshold_two_stages (n : ℕ) (P : TwoStage.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Latency.admissible (Fin n)) P.infected (Latency.diseaseFree (Fin n)) P.R0 := by
  exact TwoStage.thresholdTheorem n P hP

theorem vaccinated_two_stages (P : VaccinatedStages.Params) (hP : P.Valid) (hκ : P.γ ≤ P.κ) :
    (∀ s ∈ VaccinatedStages.admissible, ∃ u : ℝ → VaccinatedStages.State, u 0 = s ∧ Solves P.field u ∧
      (∀ t, 0 ≤ t → u t ∈ VaccinatedStages.admissible) ∧
      ∀ v : ℝ → VaccinatedStages.State, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t) ∧
    (1 < P.R0 →
      ∃ e ∈ VaccinatedStages.admissible, e ∈ P.infected ∧ P.field e = 0 ∧
        (∀ e' ∈ VaccinatedStages.admissible, e' ∈ P.infected → P.field e' = 0 → e' = e) ∧
        StableIn P.field VaccinatedStages.admissible e ∧
        ∀ u : ℝ → VaccinatedStages.State, Solves P.field u → u 0 ∈ VaccinatedStages.admissible →
          u 0 ∈ P.infected → Tendsto u atTop (𝓝 e)) := by
  exact VaccinatedStages.conjectureOfSlowSecondStage P hP hκ

theorem threshold_immune_stages (n : ℕ) (P : ImmuneStages.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (ImmuneStages.admissible (Fin n)) (ImmuneStages.infected (Fin n))
      (ImmuneStages.diseaseFree (Fin n)) P.R0 := by
  exact ImmuneStages.thresholdTheorem n P hP

theorem three_stages_unstable :
    1 < ImmuneStages.ThreeStages.example₃.R0 ∧
      ∃ e ∈ ImmuneStages.ThreeStages.admissible, e ∈ ImmuneStages.ThreeStages.infected ∧
        ImmuneStages.ThreeStages.example₃.field e = 0 ∧
        (∀ e' ∈ ImmuneStages.ThreeStages.infected,
          ImmuneStages.ThreeStages.example₃.field e' = 0 → e' = e) ∧
        ¬ StableIn ImmuneStages.ThreeStages.example₃.field ImmuneStages.ThreeStages.admissible e := by
  exact ⟨ImmuneStages.ThreeStages.one_lt_R0, ImmuneStages.ThreeStages.endemic,
    ImmuneStages.ThreeStages.endemic_admissible, ImmuneStages.ThreeStages.endemic_infected,
    ImmuneStages.ThreeStages.endemic_equilibrium,
    fun _ hI hF => ImmuneStages.ThreeStages.eq_endemic hI hF, ImmuneStages.ThreeStages.not_stable⟩

end SIRS

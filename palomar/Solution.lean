module

public import SIRS.Demography.Main
public import SIRS.Latency.Main
public import SIRS.Threshold.Main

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
of states with positive fractions:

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

theorem threshold_births (n : ℕ) (P : Demography.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
      (Demography.diseaseFree (Fin n)) P.R0 := by
  exact Demography.thresholdTheorem n P hP

theorem lyapunov_births (n : ℕ) (P : Demography.Params (Fin n)) (hP : P.Valid) (e : State (Fin n))
    (he : e ∈ Demography.admissible (Fin n)) (hI : e ∈ Demography.infected (Fin n))
    (hF : P.field e = 0) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      StrictLyapunov P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i)
          + P.δ i * e.y i / (P.δ i + P.μ i) * G (e.z i) (s.z i)) := by
  obtain ⟨⟨c, hc, hbal⟩, h⟩ := Demography.exists_lyapunov_function hP he hI hF
  obtain ⟨V, V', h1, h2, h3⟩ := h c hc hbal
  refine ⟨c, hc, strictLyapunov_of (V := V) (V' := V') (fun s => ?_) (by simp [G_self]) h2 h3⟩
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => by simp only [G]; ring

theorem threshold (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
      (Demography.diseaseFree (Fin n)) P.R0 := by
  exact (thresholdBehaviour_iff P).1 (thresholdTheorem n P hP)

theorem lyapunov (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) (e : State (Fin n))
    (he : e ∈ Demography.admissible (Fin n)) (hI : e ∈ Demography.infected (Fin n))
    (hF : P.field e = 0) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      StrictLyapunov P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i) + e.y i * G (e.z i) (s.z i)) := by
  have h := lyapunov_births n ⟨P, 0⟩ ⟨hP, fun _ => le_rfl⟩ e he hI
    (by rw [Demography.Params.field_of_μ_eq_zero rfl]; exact hF)
  rw [Demography.Params.field_of_μ_eq_zero rfl] at h
  obtain ⟨c, hc, hV⟩ := h
  refine ⟨c, hc, ?_⟩
  have hw : ∀ i, P.δ i * e.y i / (P.δ i + 0) = e.y i := fun i => by
    rw [add_zero, mul_div_cancel_left₀ _ (hP.δ_pos i).ne']
  simpa only [Pi.zero_apply, hw] using hV

theorem threshold_latency (n : ℕ) (P : Latency.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Latency.admissible (Fin n)) (Latency.infected (Fin n))
      (Latency.diseaseFree (Fin n)) P.R0 := by
  exact Latency.thresholdTheorem n P hP

theorem lyapunov_latency (n : ℕ) (P : Latency.Params (Fin n)) (hP : P.Valid)
    (e : Latency.State (Fin n)) (he : e ∈ Latency.admissible (Fin n))
    (hI : e ∈ Latency.infected (Fin n)) (hF : P.field e = 0) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      StrictLyapunov P.field (Latency.admissible (Fin n)) (Latency.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.a i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.a i) (s.a i)
          + (P.α i + P.μ i + P.δ i * e.z i) / P.α i * G (e.y i) (s.y i)
          + P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i) * G (e.z i) (s.z i)) := by
  obtain ⟨⟨c, hc, hbal⟩, h⟩ := Latency.exists_lyapunov_function hP he hI hF
  obtain ⟨V, V', h1, h2, h3⟩ := h c hc hbal
  refine ⟨c, hc, strictLyapunov_of (V := V) (V' := V') (fun s => ?_) (by simp [G_self]) h2 h3⟩
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => by simp only [G]

end SIRS

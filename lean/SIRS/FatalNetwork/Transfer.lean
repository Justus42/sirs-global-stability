module

public import SIRS.Demography.Fractions

@[expose] public section

/-!
# Two models that differ by a change of coordinates

`Conj`: a homeomorphism `φ` with inverse `ψ` that maps the solutions of `s' = F s` to those of `s' = G s`. Stability,
convergence, equilibria, and existence and uniqueness of solutions carry over.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- `φ` maps one model to the other one. -/
structure Conj (F : E → E) (G : E' → E') (A I : Set E) (B J : Set E') (φ : E → E') (ψ : E' → E) : Prop where
  cont : Continuous φ
  cont' : Continuous ψ
  left : ∀ s, ψ (φ s) = s
  right : ∀ s, φ (ψ s) = s
  solves : ∀ u, Solves F u → Solves G fun t => φ (u t)
  solves' : ∀ u, Solves G u → Solves F fun t => ψ (u t)
  adm : ∀ s, φ s ∈ B ↔ s ∈ A
  inf : ∀ s, φ s ∈ J ↔ s ∈ I

theorem eq_zero_of_solves {F : E → E} {e : E} (h : Solves F fun _ => e) : F e = 0 :=
  (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (h 0 le_rfl) (hasDerivWithinAt_const _ _ _)

/-- Stability carries over to a part of the states. -/
theorem stable_of_embedding {F : E → E} {G : E' → E'} {A : Set E} {B : Set E'} {φ : E → E'} {ψ : E' → E}
    (hφ : Continuous φ) (hψ : Continuous ψ) (left : ∀ s, ψ (φ s) = s) (solves : ∀ u, Solves F u → Solves G fun t => φ (u t))
    (adm : ∀ s ∈ A, φ s ∈ B) {e : E} (hs : StableIn G B (φ e)) : StableIn F A e := fun ε hε => by
  obtain ⟨ε', hε', h1⟩ := Metric.continuousAt_iff.1 (hψ.continuousAt (x := φ e)) ε hε
  obtain ⟨η', hη', h2⟩ := hs ε' hε'
  obtain ⟨η, hη, h3⟩ := Metric.continuousAt_iff.1 (hφ.continuousAt (x := e)) η' hη'
  refine ⟨η, hη, fun u hu h0 hd t ht => ?_⟩
  have h4 := h1 (h2 _ (solves u hu) (adm _ h0) (h3 hd) t ht)
  rwa [left, left] at h4

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- Convergence carries over to a part of the states. -/
theorem tendsto_of_embedding {φ : E → E'} {ψ : E' → E} (hψ : Continuous ψ) (left : ∀ s, ψ (φ s) = s) {u : ℝ → E} {e : E}
    (hu : Tendsto (fun t => φ (u t)) atTop (𝓝 (φ e))) : Tendsto u atTop (𝓝 e) := by
  have h1 := (hψ.tendsto (φ e)).comp hu
  rw [left] at h1
  exact h1.congr fun t => left (u t)

namespace Conj

variable {F : E → E} {G : E' → E'} {A I : Set E} {B J : Set E'} {φ : E → E'} {ψ : E' → E} (h : Conj F G A I B J φ ψ)

include h

theorem symm : Conj G F B J A I ψ φ where
  cont := h.cont'
  cont' := h.cont
  left := h.right
  right := h.left
  solves := h.solves'
  solves' := h.solves
  adm s := by rw [← h.adm, h.right]
  inf s := by rw [← h.inf, h.right]

theorem zero {s : E} (hs : F s = 0) : G (φ s) = 0 := eq_zero_of_solves (h.solves _ (solves_const hs))

theorem stable {e : E} (hs : StableIn G B (φ e)) : StableIn F A e :=
  stable_of_embedding h.cont h.cont' h.left h.solves (fun s hs => (h.adm s).2 hs) hs

theorem tendsto {u : ℝ → E} {e : E} (hu : Tendsto (fun t => φ (u t)) atTop (𝓝 (φ e))) : Tendsto u atTop (𝓝 e) :=
  tendsto_of_embedding h.cont' h.left hu

theorem solutions {s : E} (hs : ∃ u : ℝ → E', u 0 = φ s ∧ Solves G u ∧ (∀ t, 0 ≤ t → u t ∈ B) ∧
    ∀ v : ℝ → E', v 0 = φ s → Solves G v → ∀ t, 0 ≤ t → v t = u t) :
    ∃ u : ℝ → E, u 0 = s ∧ Solves F u ∧ (∀ t, 0 ≤ t → u t ∈ A) ∧
      ∀ v : ℝ → E, v 0 = s → Solves F v → ∀ t, 0 ≤ t → v t = u t := by
  obtain ⟨u, h1, h2, h3, h4⟩ := hs
  refine ⟨fun t => ψ (u t), by simp only [h1, h.left], h.solves' u h2, fun t ht => (h.symm.adm _).2 (h3 t ht),
    fun v hv0 hv t ht => ?_⟩
  change v t = ψ (u t)
  rw [← h4 (fun t => φ (v t)) (by simp only [hv0]) (h.solves v hv) t ht, h.left]

end Conj

end SIRS.FatalNetwork

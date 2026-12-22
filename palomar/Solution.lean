module

public import SIRS.Global.Main
public import SIRS.Threshold.Main

/-!
# The proofs for `Challenge.lean`

The proof development is the library `SIRS` of this project. This file only restates its results in the form
of `Challenge.lean`.
-/

public section

open Set Filter Topology

namespace SIRS

theorem threshold (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) :
    (∀ s : State (Fin n), s.Admissible →
      ∃ u : ℝ → State (Fin n), u 0 = s ∧ P.IsSolution u ∧ (∀ t, 0 ≤ t → (u t).Admissible) ∧
        ∀ v : ℝ → State (Fin n), v 0 = s → P.IsSolution v → ∀ t, 0 ≤ t → v t = u t) ∧
    (P.R0 ≤ 1 →
      (∀ e, ¬ P.IsEndemic e) ∧ LyapunovStable P (diseaseFree (Fin n)) ∧
        ∀ u : ℝ → State (Fin n), P.IsSolution u → (u 0).Admissible →
          Tendsto u atTop (𝓝 (diseaseFree (Fin n)))) ∧
    (1 < P.R0 →
      ¬ LyapunovStable P (diseaseFree (Fin n)) ∧
      (∀ u : ℝ → State (Fin n), P.IsSolution u → (u 0).Admissible → (u 0).y = 0 →
        Tendsto u atTop (𝓝 (diseaseFree (Fin n)))) ∧
      ∃ e : State (Fin n), P.IsEndemic e ∧ (∀ e', P.IsEndemic e' → e' = e) ∧ LyapunovStable P e ∧
        ∀ u : ℝ → State (Fin n), P.IsSolution u → (u 0).Admissible → (u 0).y ≠ 0 →
          Tendsto u atTop (𝓝 e)) :=
  thresholdTheorem n P hP

theorem lyapunov_function (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) (e : State (Fin n))
    (he : P.IsEndemic e) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ entropyV c e e = 0 ∧
      (∀ s : State (Fin n), (∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i) → s ≠ e → 0 < entropyV c e s) ∧
      ∀ u : ℝ → State (Fin n), P.IsSolution u → (u 0).Admissible → (u 0).y ≠ 0 →
        ∀ t, 0 < t → (∀ i, 0 < (u t).x i ∧ 0 < (u t).y i ∧ 0 < (u t).z i) ∧
          (u t ≠ e → ∃ d < 0, HasDerivAt (fun τ => entropyV c e (u τ)) d t) := by
  have heI : e ∈ Inner (Fin n) := he.inner hP
  obtain ⟨hex, hey, hez⟩ := id heI
  have : Nonempty (Fin n) := by
    by_contra h
    exact he.y_ne_zero (funext fun i => (h ⟨i⟩).elim)
  obtain ⟨c, hc0, hc⟩ := exists_balancing_weights (A := fun i j => e.x i * P.W i j * e.y j)
    hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (hex i).le (hP.irreducible.nonneg i j)) (hey j).le)
    fun i j h => mul_pos (mul_pos (hex i) h) (hey j)
  refine ⟨c, hc0, entropyV_self c heI, fun s hs hne => entropyV_pos hc0 heI
    ⟨fun i => (hs i).1, fun i => (hs i).2.1, fun i => (hs i).2.2⟩ hne, fun u hu h0 hy t ht => ?_⟩
  have hx := hu.x_pos hP h0 hy ht
  have hy' := hu.y_pos hP h0 hy ht
  have hz := hu.z_pos hP h0 hy ht
  exact ⟨fun i => ⟨hx i, hy' i, hz i⟩, fun hne => ⟨entropyVdot P c e (u t),
    entropyVdot_neg hP he.stationary hc0 hc hex hey hez hx hy' hz hne,
    (hasDerivWithinAt_entropyV hu hex hey hez ht.le hx hy' hz).hasDerivAt (Ici_mem_nhds ht)⟩⟩

end SIRS

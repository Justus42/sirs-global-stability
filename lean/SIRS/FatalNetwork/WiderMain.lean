module

public import SIRS.FatalNetwork.Shift
public import SIRS.FatalNetwork.WiderStatement

@[expose] public section

/-!
# Additional deaths of the immune in cities that vaccinate: the proof

A city with `ν i, δ i, dZ i > 0` and `Params.Milder` is a city with `dZ i = 0` in other units (`exists_shift`), so the
theorems of `SIRS/FatalNetwork/Main.lean` apply.

* `Params.condB_of`, `Params.widerB_of_condB`: the wider condition (B) contains the older one.
* `widerFatalTheorem`, `widerExtinctionTheorem`: the two statements.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

namespace Params

variable {ι : Type*} {P : Params ι}

theorem Valid.milder_of_dZ (hP : P.Valid) {i : ι} (h : P.dZ i = 0) : P.Milder i :=
  ⟨h.trans_le (hP.dA_nonneg i), h.trans_le (hP.dY_nonneg i)⟩

/-- For `dZ i = 0` the two conditions (B) are the same. -/
theorem condB_of {i : ι} (h : P.dZ i = 0) (hB : P.WiderB i) : P.CondB i :=
  ⟨hB.1, hB.2.imp_right fun h1 => ⟨h, h1.2.imp_right fun h2 => by rwa [h, add_zero] at h2⟩⟩

/-- **The wider condition (B) contains the older one.** -/
theorem Valid.widerB_of_condB (hP : P.Valid) {i : ι} (hB : P.CondB i) : P.WiderB i :=
  ⟨hB.1, hB.2.imp_right fun h1 => ⟨hP.milder_of_dZ h1.1, h1.2.imp_right fun h2 => by rwa [h1.1, add_zero]⟩⟩

/-- The numbers `f` and `k` of one city: `f` solves `(ν - f) * (δ + η - f) = δ * ν` with `0 < f < min ν η`. -/
theorem exists_root {ν δ η : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ f k : ℝ, 0 < f ∧ f < η ∧ 0 < k ∧ k ≤ 1 ∧ k * ν = ν - f ∧ δ / k = δ + η - f := by
  have hm : 0 < min ν η := lt_min hν hη
  obtain ⟨f, hf, h1⟩ : ∃ f ∈ Icc 0 (min ν η), (ν - f) * (δ + η - f) = δ * ν := by
    refine intermediate_value_Icc' hm.le (by fun_prop) ⟨?_, ?_⟩
    · rcases min_choice ν η with h | h <;> rw [h]
      · nlinarith [mul_pos hδ hν]
      · nlinarith [mul_pos hδ hη]
    · nlinarith [mul_pos hν hη]
  have h2 : f ≠ 0 := fun h => by rw [h] at h1; nlinarith [mul_pos hν hη]
  have h3 : f ≠ η := fun h => by rw [h] at h1; nlinarith [mul_pos hδ hη]
  have h4 : f < η := lt_of_le_of_ne (hf.2.trans (min_le_right _ _)) h3
  have h5 : 0 < δ + η - f := by linarith
  refine ⟨f, δ / (δ + η - f), lt_of_le_of_ne hf.1 h2.symm, h4, div_pos hδ h5, (div_le_one h5).2 (by linarith), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_eq_iff h5.ne', h1]
  · field_simp

/-- **Every city that needs it can be converted.** In a city with `ν i, δ i, dZ i > 0` and `Milder` the new rate `dZ i` is
zero, and the other cities stay as they are. -/
theorem Valid.exists_shift (hP : P.Valid) (hc : ∀ i, P.ν i = 0 ∨ P.δ i = 0 ∨ P.Milder i) :
    ∃ f k : ι → ℝ, P.Shift f k ∧ ∀ i, ((P.ν i = 0 ∨ P.δ i = 0 ∨ P.dZ i = 0) ∧ f i = 0 ∧ k i = 1) ∨
      (P.Milder i ∧ P.δ i / k i = P.δ i + P.dZ i - f i) := by
  have h : ∀ i, ∃ f k : ℝ, (0 ≤ f ∧ 0 < k ∧ k ≤ 1 ∧ k * P.ν i = P.ν i - f ∧ P.δ i / k ≤ P.δ i + P.dZ i - f ∧
      f ≤ P.dA i ∧ f ≤ P.dY i ∧ (P.μ i = 0 → k = 1)) ∧
      (((P.ν i = 0 ∨ P.δ i = 0 ∨ P.dZ i = 0) ∧ f = 0 ∧ k = 1) ∨ (P.Milder i ∧ P.δ i / k = P.δ i + P.dZ i - f)) := fun i => by
    by_cases h0 : P.ν i = 0 ∨ P.δ i = 0 ∨ P.dZ i = 0
    · exact ⟨0, 1, ⟨le_rfl, one_pos, le_rfl, by ring, by linarith [hP.dZ_nonneg i], hP.dA_nonneg i, hP.dY_nonneg i,
        fun _ => rfl⟩, Or.inl ⟨h0, rfl, rfl⟩⟩
    · push Not at h0
      obtain ⟨h1, h2, h3⟩ := h0
      have hM := ((hc i).resolve_left h1).resolve_left h2
      obtain ⟨f, k, k1, k2, k3, k4, k5, k6⟩ := exists_root ((hP.ν_nonneg i).lt_of_ne' h1) ((hP.δ_nonneg i).lt_of_ne' h2)
        ((hP.dZ_nonneg i).lt_of_ne' h3)
      exact ⟨f, k, ⟨k1.le, k3, k4, k5, k6.le, k2.le.trans hM.1, k2.le.trans hM.2, fun hμ => (h3 (hP.closed i hμ).2.2).elim⟩,
        Or.inr ⟨hM, k6⟩⟩
  choose f k h1 h2 using h
  exact ⟨f, k, ⟨fun i => (h1 i).1, fun i => (h1 i).2.1, fun i => (h1 i).2.2.1, fun i => (h1 i).2.2.2.1,
    fun i => (h1 i).2.2.2.2.1, fun i => (h1 i).2.2.2.2.2.1, fun i => (h1 i).2.2.2.2.2.2.1,
    fun i => (h1 i).2.2.2.2.2.2.2⟩, h2⟩

end Params

open SIRS.FatalNetwork.Params (condB_of CondA CondB CondC shift)

/-- **Extinction**, exactly as stated in `SIRS/FatalNetwork/WiderStatement.lean`. -/
theorem widerExtinctionTheorem : WiderExtinctionTheorem := fun n P hP hR hc => by
  obtain ⟨f, k, hS, h⟩ := hP.exists_shift hc
  refine hS.extinction hP ((hS.valid hP).of_R0_le_one (by rwa [hS.R0_eq hP]) fun i => ?_)
  change P.ν i - f i = 0 ∨ P.δ i + P.dZ i - f i - P.δ i / k i = 0 ∨ P.δ i / k i = 0
  rcases h i with ⟨h1 | h1 | h1, h2, h3⟩ | ⟨-, h1⟩
  · exact Or.inl (by rw [h1, h2, sub_zero])
  · exact Or.inr (Or.inr (by rw [h1, zero_div]))
  · exact Or.inr (Or.inl (by rw [h1, h2, h3]; ring))
  · exact Or.inr (Or.inl (by rw [h1, sub_self]))

/-- **The theorem**, exactly as stated in `SIRS/FatalNetwork/WiderStatement.lean`. -/
theorem widerFatalTheorem : WiderFatalTheorem := fun n P hP hc => by
  obtain ⟨f, k, hS, h⟩ := hP.exists_shift fun i => by
    rcases hc i with h | h | h
    · exact Or.inr (Or.inr (hP.milder_of_dZ h.2.2))
    · exact h.2.imp_right fun h1 => Or.inr h1.1
    · exact Or.inr (Or.inl h)
  refine hS.thresholdLaw hP (fatalTheorem n _ (hS.valid hP) fun i => ?_)
  rcases h i with ⟨h1, h2, h3⟩ | ⟨hM, h1⟩
  · -- the city has not changed
    have hdA : P.dA i - f i + (1 - k i) * P.κ i = P.dA i := by rw [h2, h3]; ring
    have hdY : P.dY i - f i + (1 - k i) * P.γ i = P.dY i := by rw [h2, h3]; ring
    have hdZ : P.δ i + P.dZ i - f i - P.δ i = P.dZ i := by rw [h2]; ring
    have hκ : k i * P.κ i = P.κ i := by rw [h3, one_mul]
    have hγ : k i * P.γ i = P.γ i := by rw [h3, one_mul]
    have hδ : P.δ i / k i = P.δ i := by rw [h3, div_one]
    have hν : P.ν i - f i = P.ν i := by rw [h2, sub_zero]
    have h4 : P.CondA i ∨ P.CondB i ∨ P.CondC i := by
      rcases hc i with h | h | h
      · exact Or.inl h
      · rcases h1 with h1 | h1 | h1
        · exact Or.inr (Or.inl ⟨h.1, Or.inl h1⟩)
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl (condB_of h1 h))
      · exact Or.inr (Or.inr h)
    simpa only [CondA, CondB, CondC, shift, hdA, hdY, hdZ, hκ, hγ, hδ, hν] using h4
  · -- the city has the new rate `dZ i = 0`
    have hk := hS.k_pos i
    have hdZ : (P.shift f k).dZ i = 0 := sub_eq_zero.2 h1.symm
    rcases hc i with h | h | h
    · -- no additional deaths: `f i = 0`
      have h2 : f i = 0 := le_antisymm ((hS.le_dA i).trans h.1.le) (hS.f_nonneg i)
      rcases (hP.δ_nonneg i).eq_or_lt with h3 | h3
      · exact Or.inr (Or.inr (by change P.δ i / k i = 0; rw [← h3, zero_div]))
      · have h4 : k i = 1 := by
          rw [h.2.2, h2, add_zero, sub_zero, div_eq_iff hk.ne'] at h1
          exact (mul_left_cancel₀ h3.ne' (by rw [mul_one]; exact h1)).symm
        refine Or.inl ⟨?_, ?_, hdZ⟩
        · change P.dA i - f i + (1 - k i) * P.κ i = 0
          rw [h.1, h2, h4]; ring
        · change P.dY i - f i + (1 - k i) * P.γ i = 0
          rw [h.2.1, h2, h4]; ring
    · refine Or.inr (Or.inl ⟨mul_pos hk h.1, h.2.imp (fun h2 => ?_) fun h2 => ⟨hdZ, h2.2.imp (fun h3 => ?_) fun h3 => ?_⟩⟩)
      · have h3 := hS.vaccination i
        change P.ν i - f i = 0
        rw [← h3, h2, mul_zero]
      · have h4 := mul_le_mul_of_nonneg_left h3 hk.le
        change k i * P.κ i * (P.α i + k i * P.κ i + (P.dA i - f i + (1 - k i) * P.κ i))
          ≤ k i * P.κ i * (k i * P.γ i + (P.dY i - f i + (1 - k i) * P.γ i)) + P.α i * (k i * P.γ i)
        linarith
      · have h4 := mul_le_mul_of_nonneg_left h3 hk.le
        change k i * P.κ i * (P.δ i / k i)
          ≤ k i * P.κ i * (k i * P.γ i + (P.dY i - f i + (1 - k i) * P.γ i)) + P.α i * (k i * P.γ i)
        rw [h1]
        linarith
    · exact Or.inr (Or.inr (by change P.δ i / k i = 0; rw [show P.δ i = 0 from h, zero_div]))

end SIRS.FatalNetwork

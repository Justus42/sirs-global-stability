module

public import SIRS.FatalNetwork.Interface

@[expose] public section

/-!
# Tools: slopes of functions with a cut, primitives, and averages over the past

`LDini.cut`: a function that agrees with one of two functions at every time. `exists_primitive_real`: a primitive on the
whole line with a strict minimum. `average_term`: a decreasing function `H` of an average over the past.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

/-- A function that agrees near `t` with one of two functions at every time. -/
theorem LDini.cut {f₁ f₂ f σ : ℝ → ℝ} {σ₀ t d d₁ d₂ : ℝ} (hσ : ContinuousWithinAt σ (Iic t) t)
    (h₁ : ∀ s, σ₀ ≤ σ s → f s = f₁ s) (h₂ : ∀ s, σ s ≤ σ₀ → f s = f₂ s)
    (hd₁ : σ₀ ≤ σ t → LDini f₁ t d₁ ∧ d₁ ≤ d) (hd₂ : σ t ≤ σ₀ → LDini f₂ t d₂ ∧ d₂ ≤ d) : LDini f t d := by
  have hσ' : Tendsto σ (𝓝[<] t) (𝓝 (σ t)) := hσ.mono_left (nhdsWithin_mono t fun _ h => (mem_Iio.1 h).le)
  rcases lt_trichotomy (σ t) σ₀ with h | h | h
  · obtain ⟨h3, h4⟩ := hd₂ h.le
    exact (h3.congr ((hσ'.eventually (gt_mem_nhds h)).mono fun s hs => h₂ s hs.le) (h₂ t h.le)).mono h4
  · obtain ⟨h3, h4⟩ := hd₂ h.le
    obtain ⟨h5, h6⟩ := hd₁ h.ge
    intro ε hε
    filter_upwards [h3.mono h4 ε hε, h5.mono h6 ε hε] with s h7 h8
    rcases le_total (σ s) σ₀ with h9 | h9
    · rw [h₂ s h9, h₂ t h.le]; exact h7
    · rw [h₁ s h9, h₁ t h.ge]; exact h8
  · obtain ⟨h3, h4⟩ := hd₁ h.le
    exact (h3.congr ((hσ'.eventually (lt_mem_nhds h)).mono fun s hs => h₁ s hs.le) (h₁ t h.le)).mono h4

/-- A primitive on the whole line. -/
theorem exists_primitive_real {g : ℝ → ℝ} {m : ℝ} (hg : Continuous g) (hneg : ∀ z, z < m → g z < 0)
    (hpos : ∀ z, m < z → 0 < g z) :
    ∃ S : ℝ → ℝ, (∀ z, HasDerivAt S (g z) z) ∧ S m = 0 ∧ (∀ z, 0 ≤ S z) ∧ ∀ z, S z = 0 → z = m := by
  have hS : ∀ z, z ≠ m → 0 < ∫ x in m..z, g x := fun z hz => by
    rcases lt_or_gt_of_ne hz with h | h
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on (hg.neg.intervalIntegrable _ _)
        (fun x hx => neg_pos.2 (hneg x hx.2)) h
    · exact intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
        (fun x hx => hpos x hx.1) h
  refine ⟨fun z => ∫ x in m..z, g x, fun z => ?_, by simp, fun z => ?_, fun z hz => ?_⟩
  · exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  · by_cases h : z = m
    · simp [h]
    · exact (hS z h).le
  · by_contra h
    exact (hS z h).ne' hz

/-- An average `Y` over the past of `σ`, with `Y' = n * (σ - Y) + μ * (m - Y)`, and a decreasing function `H` that
vanishes at `m`. -/
theorem average_term {H : ℝ → ℝ} {m n μ σ Y : ℝ} (hH : Antitone H) (hm : H m = 0) (hn : 0 < n) (hμ : 0 ≤ μ) :
    1 / n * (-H Y * (n * (σ - Y) + μ * (m - Y))) ≤ (Y - σ) * H σ := by
  have h1 : 0 ≤ (Y - σ) * (H σ - H Y) := by
    rcases le_total Y σ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hH h])
    · exact mul_nonneg (by linarith) (by linarith [hH h])
  have h2 : 0 ≤ (m - Y) * H Y := by
    rcases le_total Y m with h | h
    · exact mul_nonneg (by linarith) (by linarith [hH h])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hH h])
  have h3 : 1 / n * (-H Y * (n * (σ - Y) + μ * (m - Y))) = (Y - σ) * H Y - μ / n * ((m - Y) * H Y) := by
    field_simp; ring
  have h4 : 0 ≤ μ / n * ((m - Y) * H Y) := by positivity
  rw [h3]; linarith

/-- In a city in which the disease kills there are births. -/
theorem City.Ok.μ_pos {C : City} (h : C.Ok) (hd : ¬C.NoDeaths) : 0 < C.μ :=
  h.μ_nonneg.lt_of_ne fun h0 => hd (h.closed h0.symm)

/-- **Condition (D)**: recovery in the first stage is so fast that `CondB` fails. There is no vaccination in the city, or
the immune do not die from the disease and immunity is not much shorter than the second stage. -/
def City.CondD (C : City) : Prop :=
  0 < C.γ ∧ C.κ * (C.γ + C.dY) + C.α * C.γ < C.κ * (C.α + C.κ + C.dA) ∧
    (C.ν = 0 ∨ (C.dZ = 0 ∧ C.κ * (C.δ - (C.γ + C.dY)) ≤ C.α * C.γ))

end SIRS.FatalNetwork

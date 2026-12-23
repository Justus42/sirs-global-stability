module

public import SIRS.VaccinatedStages.Passive

@[expose] public section

/-!
# Two infectious stages with vaccination: convenient units

`Rates.Normal`: the mean duration of an infection and the number of infected people at the equilibrium
are `1`, and direct recovery from the first stage is slower than the average recovery, `κ < 1`.

In these units `good_of_gain` reduces `Rates.Good` to two inequalities between real numbers, one for
infections from the first stage only (`gain₀`) and one for the second stage only (`gain₁`). Storage
functions may be given in terms of the immune people and the second stage (`StoresV.of_form`) or in
terms of `ξ` and `ξ'` as in `Storage.lean`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

/-- What infections from the first stage add to the Lyapunov function, without the storage. Here
`1 - D` is the inflow of susceptible people, and `p` is the derivative of the part for them. -/
def gain₀ (s e p D : ℝ) : ℝ := e * ((s - 1) - s * p) - (s - 1) + p * (1 - D)

/-- What infections from the second stage add to the Lyapunov function, without the storage. -/
noncomputable def gain₁ (s e v p D : ℝ) : ℝ :=
  v * ((s - 1) - s * p) + 2 - s * v / e - e / v + p * (1 - D)

namespace Rates

/-- Convenient units, and `κ < 1`. -/
structure Normal (R : Rates) : Prop where
  valid : R.Valid
  δ_pos : 0 < R.δ
  κ_lt : R.κ < 1
  sum : R.E + R.Y = 1
  one : (R.α + R.κ) * R.E = 1

variable {R : Rates}

theorem Normal.eq_γ (h : R.Normal) : R.γ * (R.α + R.κ) = R.α + R.γ := by
  have h1 : (R.α + R.γ) * R.E = R.γ := by linear_combination h.valid.eq_Y + R.γ * h.sum
  linear_combination (R.α + R.γ) * h.one - (R.α + R.κ) * h1

theorem Normal.m_pos (h : R.Normal) : 0 < R.α + R.γ := add_pos h.valid.α_pos h.valid.γ_pos

theorem Normal.eq_Y (h : R.Normal) : R.Y * (R.α + R.γ) = R.α := by
  linear_combination R.α * h.sum - h.valid.eq_Y

theorem Normal.balance (h : R.Normal) : (R.ν + R.δ) * (R.X₀ - R.X) = 1 + R.δ := by
  rw [h.valid.balance, h.sum, h.one]; ring

/-- As `Rates.Stores`, with the relative deviation of the second stage. -/
def StoresV (R : Rates) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, (∀ η₁ η₀ : ℝ, 0 ≤ a * η₁ ^ 2 + b * (η₁ * η₀) + c * η₀ ^ 2) ∧
    ∀ xh η₁ η₀ : ℝ, (2 * a * η₁ + b * η₀) * osc R.α R.κ R.γ R.δ xh η₁ η₀
        + (b * η₁ + 2 * c * η₀) * η₁
      ≤ -F xh ((R.ν - R.κ) * η₁ + (R.α + R.γ) * (R.ν - 1) * η₀)
        (-((R.α + R.γ) * (η₁ + (R.ν + R.δ) * η₀)))

/-- A storage function in terms of the immune people `z` and the second stage `v`. -/
theorem StoresV.of_form {F : ℝ → ℝ → ℝ → ℝ} (a b c : ℝ)
    (h0 : ∀ z v : ℝ, 0 ≤ a * z ^ 2 + b * (z * v) + c * v ^ 2)
    (h : ∀ x z v : ℝ, (2 * a * z + b * v) * ((R.ν - R.κ) * x - (R.κ + R.δ) * z + (1 - R.κ) * v)
      + (b * z + 2 * c * v) * (-((R.α + R.γ) * (x + z + v))) ≤ -F x z v) : R.StoresV F := by
  refine ⟨a * (R.ν - R.κ) ^ 2 - b * ((R.ν - R.κ) * (R.α + R.γ)) + c * (R.α + R.γ) ^ 2,
    2 * a * ((R.ν - R.κ) * ((R.α + R.γ) * (R.ν - 1)))
      - b * ((R.ν - R.κ) * ((R.α + R.γ) * (R.ν + R.δ)) + (R.α + R.γ) ^ 2 * (R.ν - 1))
      + 2 * c * ((R.α + R.γ) ^ 2 * (R.ν + R.δ)),
    a * ((R.α + R.γ) * (R.ν - 1)) ^ 2 - b * ((R.α + R.γ) ^ 2 * ((R.ν - 1) * (R.ν + R.δ)))
      + c * ((R.α + R.γ) * (R.ν + R.δ)) ^ 2, fun η₁ η₀ => ?_, fun xh η₁ η₀ => ?_⟩
  · refine (h0 ((R.ν - R.κ) * η₁ + (R.α + R.γ) * (R.ν - 1) * η₀)
      (-((R.α + R.γ) * (η₁ + (R.ν + R.δ) * η₀)))).trans_eq ?_
    ring
  · refine le_trans (le_of_eq ?_) (h xh ((R.ν - R.κ) * η₁ + (R.α + R.γ) * (R.ν - 1) * η₀)
      (-((R.α + R.γ) * (η₁ + (R.ν + R.δ) * η₀))))
    unfold osc
    ring

/-- **`Good` from two inequalities**, in convenient units. -/
theorem good_of_gain (h : R.Normal) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψs : ∀ s, 0 ≤ s → 0 ≤ (s - 1) * ψ s) {F₀ F₁ : ℝ → ℝ → ℝ → ℝ}
    (hF₀ : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => F₀ p.1 p.2.1 p.2.2)
    (hF₁ : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => F₁ p.1 p.2.1 p.2.2)
    (hS₀ : R.StoresV F₀) (hS₁ : R.StoresV F₁)
    (H : ∀ s e v x M, 0 ≤ s → 0 < e → 0 < v → R.X * s ≤ R.X₀ → x = R.X * (s - 1) →
      M = R.E * e + R.Y * v →
      (gain₀ s e (ψ s) ((R.ν + R.δ) * x + R.δ * (M - 1)) - F₀ x (1 - M - x) (v - 1) ≤ 0 ∧
        (s ≠ 1 → gain₀ s e (ψ s) ((R.ν + R.δ) * x + R.δ * (M - 1)) - F₀ x (1 - M - x) (v - 1) < 0)) ∧
      (gain₁ s e v (ψ s) ((R.ν + R.δ) * x + R.δ * (M - 1)) - F₁ x (1 - M - x) (v - 1) ≤ 0 ∧
        (s ≠ 1 →
          gain₁ s e v (ψ s) ((R.ν + R.δ) * x + R.δ * (M - 1)) - F₁ x (1 - M - x) (v - 1) < 0))) :
    R.Good := by
  have hR := h.valid
  have hq0 := hR.q_nonneg
  have hq1 : 0 ≤ 1 - R.q := sub_nonneg.2 hR.q_le_one
  have hα := hR.α_pos
  have hm := h.m_pos
  have hY := hR.Y_pos
  refine good_of_form hR h.δ_pos h.one h.eq_γ hψ hψs (F := fun x z y =>
    (1 - R.q) * F₀ x z ((R.α + R.γ) / R.α * y) + R.q * F₁ x z ((R.α + R.γ) / R.α * y)) ?_ ?_
    fun s e v hs he hv _ h2 => ?_
  · have g : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (R.α + R.γ) / R.α * p.2.2) := by
      fun_prop
    exact (contDiff_const.mul (hF₀.comp g)).add (contDiff_const.mul (hF₁.comp g))
  · obtain ⟨a, b, c, hp, hd⟩ := hS₀
    obtain ⟨a', b', c', hp', hd'⟩ := hS₁
    refine ⟨(1 - R.q) * a + R.q * a', (1 - R.q) * b + R.q * b', (1 - R.q) * c + R.q * c',
      fun η₁ η₀ => ?_, fun xh η₁ η₀ => ?_⟩
    · have := add_nonneg (mul_nonneg hq1 (hp η₁ η₀)) (mul_nonneg hq0 (hp' η₁ η₀))
      linarith
    · have h1 := add_le_add (mul_le_mul_of_nonneg_left (hd xh η₁ η₀) hq1)
        (mul_le_mul_of_nonneg_left (hd' xh η₁ η₀) hq0)
      have h2 : (R.α + R.γ) / R.α * -(R.α * (η₁ + (R.ν + R.δ) * η₀))
          = -((R.α + R.γ) * (η₁ + (R.ν + R.δ) * η₀)) := by field_simp
      simp only [h2]
      linarith
  · obtain ⟨⟨l0, l0'⟩, l1, l1'⟩ := H s e v _ _ hs he hv h2 rfl rfl
    have hz : R.zh s e v = 1 - (R.E * e + R.Y * v) - R.X * (s - 1) := by
      unfold zh; linear_combination h.sum
    have hy : (R.α + R.γ) / R.α * R.yh v = v - 1 := by
      unfold yh
      rw [div_mul_eq_mul_div, div_eq_iff hα.ne']
      linear_combination (v - 1) * h.eq_Y
    have key : R.rate ψ (fun x z y => (1 - R.q) * F₀ x z ((R.α + R.γ) / R.α * y)
          + R.q * F₁ x z ((R.α + R.γ) / R.α * y)) s e v
        = (1 - R.q) * (gain₀ s e (ψ s) ((R.ν + R.δ) * (R.X * (s - 1))
            + R.δ * (R.E * e + R.Y * v - 1))
            - F₀ (R.X * (s - 1)) (1 - (R.E * e + R.Y * v) - R.X * (s - 1)) (v - 1))
          + R.q * (gain₁ s e v (ψ s) ((R.ν + R.δ) * (R.X * (s - 1))
            + R.δ * (R.E * e + R.Y * v - 1))
            - F₁ (R.X * (s - 1)) (1 - (R.E * e + R.Y * v) - R.X * (s - 1)) (v - 1)) := by
      unfold rate
      simp only [hy, hz]
      unfold gain₀ gain₁ inc
      field_simp
      ring
    rw [key]
    have t0 := mul_nonpos_of_nonneg_of_nonpos hq1 l0
    have t1 := mul_nonpos_of_nonneg_of_nonpos hq0 l1
    refine ⟨by linarith, fun hs1 => ?_⟩
    rcases hq0.eq_or_lt with hq | hq
    · rw [← hq] at t1 ⊢
      linarith [l0' hs1]
    · linarith [mul_neg_of_pos_of_neg hq (l1' hs1)]

end Rates

end SIRS.VaccinatedStages
